"""Writer-disjoint inference through trained SVD meshes and a trenched SOI heat model."""

import argparse
from concurrent.futures import ProcessPoolExecutor
import numpy as np
from .mzi import clements_decompose
from .wave_mesh import matched_alternating_angles
from .wave_mesh import Mesh, mix
from .soi_heat import (
    Stack,
    PITCH,
    PHASE_PER_K,
    chip,
    heat_blocks,
    bypass_phases,
    rails_at_gates,
    Sensors,
    PPI,
)
from .soi_operator import OUT, write_csv, draw_field, NOISE_K

LEVELS = (0.01, 0.04, 0.10)
SEEDS = (17, 31, 67)
POLICIES = ("bare", "edge2_full", "mid2_full", "edge2_sparse", "mid2_sparse")


def compiled(m, ws):
    ts = []
    ps = []
    outs = []
    sigmas = []
    maxerr = 0.0
    for w in ws.astype(float):
        left, s, right = np.linalg.svd(w)
        sigmas.append(s)
        for mat in (left, right):
            gates, t, p, d = clements_decompose(mat)
            assert [(g.col, g.p) for g in gates] == [(g.col, g.p) for g in m.gates]
            out = np.exp(1j * d)[:, None]
            err = np.max(abs(out * m.transfer(m.blocks(t, p)) - mat))
            maxerr = max(err, maxerr)
            ts.append(t)
            ps.append(p)
            outs.append(out)
    if maxerr > 2e-8:
        raise ArithmeticError(f"Clements reconstruction {maxerr}")
    return np.array(ts), np.array(ps), np.array(outs), np.array(sigmas), maxerr


def program(m, t, p, alt):
    mapped = np.array([matched_alternating_angles(m, row)[0] for row in p]) if alt else p
    phase = np.mod(mapped, 2 * np.pi)
    phase[np.minimum(phase, 2 * np.pi - phase) < 1e-10] = 0.0
    power = np.zeros((len(p), 2 * m.n, m.n))
    power[:, 2 * m.col, m.port] = PPI * t / np.pi
    power[:, 2 * m.col + 1, m.port + (m.odd if alt else 0)] = PPI * phase / np.pi
    return power


def batch_commands(m, T, alt):
    tu, tl, eu, el = rails_at_gates(m, T)
    lower = m.odd if alt else np.zeros(len(m.port), bool)
    dt = tu + tl + 2 * np.where(lower, eu, el)
    dp = np.where(lower, el - eu, eu - el)
    arm = m.port + lower
    straight = np.zeros((len(T), m.n, m.n))
    idle = bypass_phases(m, T)
    straight[:, ::2, 0], straight[:, ::2, -1] = idle[:, :, 0], idle[:, :, 1]
    f = np.zeros((len(T), m.n + 1, m.n))
    b = np.zeros_like(f)
    for c, (s, p, bar) in enumerate(m.columns):
        v = f[:, c + 1]
        v[:] = f[:, c]
        mix(v, p, bar)
        v[:, p] += dt[:, s] * 0.5
        v[:, p + 1] += dt[:, s] * 0.5
        v[:, arm[s]] += dp[:, s]
        v += straight[:, c]
    for c in reversed(range(m.n)):
        s, p, bar = m.columns[c]
        v = b[:, c]
        v[:] = b[:, c + 1] + straight[:, c]
        v[:, arm[s]] += dp[:, s]
        mix(v, p, bar)
        v[:, p] += dt[:, s] * 0.5
        v[:, p + 1] += dt[:, s] * 0.5
    prof = f + b
    prof -= prof.mean(axis=2, keepdims=True)
    result = {}
    for key in ("edge2", "mid2"):
        cuts = m.cuts[key]
        m.calibrate(0.0, prof[0], key)
        rhs = prof[:, cuts, :].reshape(len(T), -1)
        phase = -rhs @ m._inverses[key].T
        result[key] = phase.reshape(len(T), len(cuts), m.n)
    return result


class FixedSensorCommands:
    """An offline filter whose sole runtime input is the thermometer array."""

    def __init__(self, maps):
        from types import MappingProxyType

        for coefficients in maps.values():
            coefficients.setflags(write=False)
        self.maps = MappingProxyType(maps)

    def __call__(self, measurements):
        obs = measurements.reshape(len(measurements), -1)
        return {pol: np.einsum("bi,bicn->bcn", obs, coefficients) for pol, coefficients in self.maps.items()}


class SensorFilter:
    """Predict screen commands from local readings and a programmed thermal Green model."""

    def __init__(self, m, stack, sens, power, alt, phase_reference=False):
        # Unit source responses depend on geometry only. Source deposition scales with nominal power.
        c = np.r_[2 * m.col, 2 * m.col + 1]
        r = np.r_[m.port, m.port + (m.odd if alt else 0)]
        idx = np.arange(len(c))
        basis = np.zeros((len(c), 2 * m.n, m.n))
        basis[idx, c, r] = 1.0
        avg, point = stack.temperature(basis)
        self.command = batch_commands(m, avg, alt)
        if phase_reference:
            self.command["reference"] = (PHASE_PER_K / m.n) * avg.sum(axis=(1, 2))[:, None, None]
        self.measured = point[:, sens.x[:, None], sens.y].reshape(len(c), -1)
        self.scales = power[:, c, r]
        self.dist2 = ((c[:, None] - c) / (2 * m.n)) ** 2 + ((r[:, None] - r) / m.n) ** 2
        self._maps = {}

    def freeze(self, level, u):
        # A tuple represents an equally weighted prior over correlation lengths.
        lengths = (u,) if np.isscalar(u) else tuple(u)
        key = level, lengths
        if key not in self._maps:
            cov = sum(np.exp(-self.dist2 / (2 * length**2)) for length in lengths) / len(lengths)
            filters = {pol: [] for pol in self.command}
            for bias in self.scales:
                cross = bias[:, None] * (cov @ ((level**2 * bias)[:, None] * self.measured))
                gram = self.measured.T @ cross
                gram.flat[:: len(gram) + 1] += NOISE_K**2
                filt = np.linalg.solve(gram, cross.T)
                for pol, A in self.command.items():
                    filters[pol].append((filt @ A.reshape(len(bias), -1)).reshape(len(gram), *A.shape[1:]))
            self._maps[key] = FixedSensorCommands({pol: np.array(v) for pol, v in filters.items()})
        return self._maps[key]

    def evaluate(self, measurements, level, u):
        return self.freeze(level, u)(measurements)


def logits(x, weights, params):
    h = x
    for w, b in zip(weights, params["b"]):
        h = abs(h @ w.T) + b
    return h @ params["readout"].T + params["intercept"]


def execute(item):
    seed, method, draws, stage = item
    confirm = stage != "task"
    m = Mesh(16)
    st = chip(m.n)
    sens = Sensors(m.n, 2 * m.n)
    physical = st
    if stage == "mismatch":
        cuts = (np.arange(2, m.n - 1, 4) + 0.5) * PITCH
        physical = Stack(np.arange(m.n) * PITCH, 2 * m.n, cuts, subx=6, dy=2.0, split_z=2, width=2.0)
    with np.load(OUT / "optdigits.npz") as data, np.load(OUT / "preprocessing.npz") as pre:
        test = data["test"]
        x = (test[:, :-1] / 16.0 - pre["center"]) @ pre["projection"] / pre["scale"] + pre["pedestal"]
        y = test[:, -1]
    with np.load(OUT / f"weights_{seed}_{method}.npz") as weights:
        params = dict(weights)
    ws = params["w"]
    baseline = logits(x, ws, params)
    t, p, out, s, maxerr = compiled(m, ws)
    products = lambda matrices: (matrices[::2] * s[:, None, :]) @ matrices[1::2]
    nominal = products(np.asarray([d * m.transfer(m.blocks(th, ph)) for th, ph, d in zip(t, p, out)]))
    nominal_logits = logits(x, nominal, params)
    np.testing.assert_allclose(nominal_logits, baseline, atol=4e-6)
    ref = baseline.argmax(axis=1)
    np.testing.assert_array_equal(nominal_logits.argmax(axis=1), ref)
    accuracy = np.mean(ref == y)
    rows = []
    for alt in (False, True):
        power = program(m, t, p, alt)
        if confirm:
            estimator = SensorFilter(m, st, sens, power, alt)
        start = {"task": 0, "confirmation": 32, "mismatch": 64}[stage]
        for replicate in range(draws):
            sample = start + replicate % 32 + 96 * (replicate // 32)
            rng = np.random.default_rng(743512 + sample)
            # A package-wide smooth power-gain fluctuation mixed with independent mesh fluctuations.
            f = (draw_field(rng, m.n, 0.3, 1) + draw_field(rng, m.n, 0.3, len(t))) / np.sqrt(2.0)
            avg, point = physical.temperature(f * power, point_fraction=0.75)
            therm_noise = rng.normal(scale=NOISE_K, size=point.shape)
            cmd = batch_commands(m, avg, alt)
            est_signal = batch_commands(m, sens.estimate(point, 0.0), alt)
            est_noise = batch_commands(m, sens.estimate(therm_noise, 0.0), alt)
            base = dict(
                seed=seed,
                training=method,
                alt=int(alt),
                draw=sample,
                epoch=int(params["epoch"]),
                zero_acc=accuracy,
                compile_max=maxerr,
                mean_mesh_power_W=power.sum(axis=(1, 2)).mean(),
            )
            for level in (
                (0.02,) if stage == "mismatch" else (0.0, 0.01, 0.02, 0.04, 0.10) if confirm else LEVELS
            ):
                blocks = [
                    heat_blocks(m, th, ph, rr, idle)
                    for th, ph, idle, *rr in zip(
                        t, p, bypass_phases(m, level * avg), *rails_at_gates(m, level * avg)
                    )
                ]
                extra = {}
                if confirm:
                    observed = (level * point + therm_noise)[:, sens.x[:, None], sens.y]
                    extra = {
                        "filter": estimator.evaluate(observed, level, 0.3),
                        "short": estimator.evaluate(observed, level, 0.15),
                    }
                for policy in (*POLICIES, *(f"{k}_{o}" for o in extra for k in ("edge2", "mid2"))):
                    screen, _, observation = policy.partition("_")
                    config = None
                    if observation:
                        if observation in extra:
                            config = extra[observation][screen]
                        elif observation == "full":
                            config = level * cmd[screen]
                        else:
                            config = level * est_signal[screen] + est_noise[screen]
                    matrices = np.array(
                        [
                            d * m.transfer(g, dict(zip(m.cuts[screen], config[i])) if observation else None)
                            for i, (d, g) in enumerate(zip(out, blocks))
                        ]
                    )
                    effective = products(matrices)
                    pred = logits(x, effective, params).argmax(axis=1)
                    rows.append(
                        dict(
                            **base,
                            gain_rms=level,
                            policy=policy,
                            correct=int(sum(pred == y)),
                            examples=len(y),
                            agreement=np.mean(pred == ref),
                            relative_weight_error=np.linalg.norm(effective - ws) / np.linalg.norm(ws),
                        )
                    )
        print("inference", seed, method, alt, accuracy, flush=True)
    write_csv(OUT / f"{stage}_{seed}_{method}.csv", rows)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--workers", type=int, default=3)
    parser.add_argument("--draws", type=int, default=32)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--confirm", action="store_true")
    group.add_argument("--mismatch", action="store_true")
    args = parser.parse_args()
    with ProcessPoolExecutor(args.workers) as pool:
        list(
            pool.map(
                execute,
                [
                    (
                        s,
                        t,
                        args.draws,
                        "mismatch" if args.mismatch else "confirmation" if args.confirm else "task",
                    )
                    for s in SEEDS
                    for t in ("clean", "noise")
                ],
            )
        )
