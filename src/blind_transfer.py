"""Test frozen sparse controllers against an evaluator with known noise parameters."""

import argparse
from concurrent.futures import ProcessPoolExecutor
import hashlib
import numpy as np
import torch
from .soi_heat import chip, Sensors, heat_blocks, bypass_phases, rails_at_gates
from .soi_inference import SensorFilter, compiled, program, batch_commands, logits
from .soi_operator import OUT as DIGITS, draw_field, NOISE_K, write_csv
from .transfer_tasks import OUT, CACHE, SEEDS, load_checkpoint
from .wave_mesh import Mesh

NOMINAL = (0.02, 0.30)
GRID = {u: (0.01, 0.02, 0.04) for u in (0.08, 0.15, 0.30, 0.70, 1.5)}
WIDE = {0.08: (0.02,), 0.30: (0.005, 0.01, 0.02, 0.04), 0.70: (0.02,)}
POLICIES = ("bare", "edge2_blind", "mid2_blind", "edge2_matched", "mid2_matched", "mid2_full", "mid2_interp")


def fingerprint(f):
    h = hashlib.sha256()
    for k in sorted(f.maps):
        h.update(f.maps[k].tobytes())
    return h.hexdigest()


class TaskReadout:
    def __init__(self, task, seed, training, device):
        self.task = task
        self.device = device
        if task == "digits":
            with np.load(DIGITS / "optdigits.npz") as d, np.load(DIGITS / "preprocessing.npz") as pre:
                v = d["test"]
                y = v[:, -1].astype(int)
                x = (v[:, :-1] / 16.0 - pre["center"]) @ pre["projection"] / pre["scale"] + pre["pedestal"]
            with np.load(DIGITS / f"weights_{seed}_{training}.npz") as w:
                params = dict(w)
            self.weights = params["w"]
            self.x = self.tensor(x)
            self.b = self.tensor(params["b"])
            self.head = self.tensor(params["readout"].T)
            self.intercept = self.tensor(params["intercept"])
            self.digital_base = logits(x, self.weights, params)
        else:
            with np.load(CACHE / f"prepared_{task}.npz") as d:
                x, y = d["test"], d["yt"]
            model = load_checkpoint(task, seed, training)
            self.weights = model.w.detach().numpy().copy()
            with torch.no_grad():
                self.digital_base = model(torch.from_numpy(x)).numpy()
            self.model = model.to(device)
            self.x = self.tensor(x)
            if task == "fashion":
                self.b = model.b
                self.head = model.readout.weight.T
                self.intercept = model.readout.bias
            else:
                self.tokens, self.cls = model.tokens(self.x)
        self.y = torch.as_tensor(y.astype("int64"), device=device)
        self.base_acc = (self.digital_base.argmax(1) == y).mean()

    def tensor(self, array):
        return torch.as_tensor(np.ascontiguousarray(array), dtype=torch.float32, device=self.device)

    def scores(self, weights):
        if self.task == "har":
            # Fixed-phase in-phase readout, with the same LO at every drift level.
            return torch.vmap(lambda w: self.model.attention(self.tokens, self.cls, w))(
                self.tensor(weights.real)
            )
        # One real GEMM gives the two field quadratures prior to optical magnitude readout.
        matrices = self.tensor(np.concatenate((weights.real, weights.imag), axis=2)).transpose(-1, -2)
        h = self.x.expand(len(weights), -1, -1)
        for m, b in zip(matrices.unbind(1), self.b):
            re, im = torch.bmm(h, m).chunk(2, dim=-1)
            h = (re.square() + im.square()).sqrt() + b
        return h @ self.head + self.intercept

    def measure(self, weights):
        sc = self.scores(weights)
        correct = (sc.argmax(2) == self.y).sum(1)
        loss = -sc.log_softmax(2).gather(2, self.y[None, :, None].expand(len(weights), -1, -1)).mean((1, 2))
        return correct.cpu().numpy(), loss.cpu().numpy()


def matrices(m, blocks, diagonal, s, nominal, screen, config):
    factors = np.asarray(
        [
            d * m.transfer(g, dict(zip(m.cuts[screen], config[i])) if config is not None else None)
            for i, (d, g) in enumerate(zip(diagonal, blocks))
        ]
    )
    trace = np.einsum("bij,bij->b", nominal.conj(), factors)
    d2 = np.maximum(0.0, 2.0 - 2.0 * abs(trace) / m.n).mean()
    return (factors[::2] * s[:, None, :]) @ factors[1::2], d2


@torch.no_grad()
def run(item):
    task, seed, training, draws, device, mixture = item
    torch.set_num_threads(1)
    reader = TaskReadout(task, seed, training, device)
    ws = reader.weights
    n = ws.shape[-1]
    m = Mesh(n)
    stack = chip(n)
    sens = Sensors(n, 2 * n)
    t, p, out, s, compile_err = compiled(m, ws)
    nominal = np.asarray([d * m.transfer(m.blocks(tt, pp)) for tt, pp, d in zip(t, p, out)])
    compiled_ws = (nominal[::2] * s[:, None, :]) @ nominal[1::2]
    np.testing.assert_allclose(compiled_ws, ws, atol=2e-9)
    score = reader.scores(compiled_ws[None]).squeeze(0).cpu().numpy()
    np.testing.assert_allclose(score, reader.digital_base, atol=0.0012, rtol=0.0005)
    assert np.array_equal(score.argmax(1), reader.digital_base.argmax(1))
    base_nll = np.mean(
        np.logaddexp.reduce(score.astype(float), axis=1)
        - score[np.arange(len(score)), reader.y.cpu().numpy()]
    )
    ablations = []
    if task == "har":
        for ab in ("off", "uniform"):
            z = reader.model.attention(reader.tokens, reader.cls, reader.model.w, ab)
            ablations.append(
                dict(
                    seed=seed,
                    training=training,
                    ablation=ab,
                    accuracy=float((z.argmax(1) == reader.y).float().mean()),
                    loss=float(torch.nn.functional.cross_entropy(z, reader.y)),
                )
            )
        write_csv(OUT / f"ablation_{seed}_{training}.csv", ablations)
    rows = []
    grid = GRID if task == "digits" else WIDE
    for alt in (False, True):
        power = program(m, t, p, alt)
        estimator = SensorFilter(m, stack, sens, power, alt)
        fixed = estimator.freeze(*NOMINAL)
        stamp = fingerprint(fixed)
        broadband = estimator.freeze(NOMINAL[0], tuple(GRID)) if mixture else None
        mixture_stamp = fingerprint(broadband) if mixture else ""
        policies = (
            ("bare", "edge2_blind", "mid2_blind", "edge2_mixture", "mid2_mixture", "mid2_matched")
            if mixture
            else POLICIES
        )
        for u, levels in grid.items():
            references = {level: estimator.freeze(level, u) for level in levels}
            for draw in range(draws):
                # Same latent innovations and noisy sensor reads for paired policies, seeds and layouts.
                rng = np.random.default_rng(
                    1189273 + int(mixture) * 100000 + 10000 * ("digits", "fashion", "har").index(task) + draw
                )
                f = (draw_field(rng, n, u, 1) + draw_field(rng, n, u, len(t))) / np.sqrt(2.0)
                avg, point = stack.temperature(f * power, point_fraction=0.75)
                noise = rng.normal(0, NOISE_K, (len(t), len(sens.x), len(sens.y)))
                observed_signal = point[:, sens.x[:, None], sens.y]
                full = batch_commands(m, avg, alt)["mid2"]
                for level in levels:
                    obs = level * observed_signal + noise
                    blind = fixed(obs)
                    matched = references[level](obs)
                    broad = broadband(obs) if mixture else None
                    estimate = sens.wx @ obs @ sens.wy.T
                    interp = batch_commands(m, estimate, alt)["mid2"]
                    blocks = [
                        heat_blocks(m, tt, pp, rr, idle)
                        for tt, pp, idle, *rr in zip(
                            t, p, bypass_phases(m, level * avg), *rails_at_gates(m, level * avg)
                        )
                    ]
                    weighed = []
                    details = []
                    for key in policies:
                        screen, _, control = key.partition("_")
                        config = None
                        if control == "blind":
                            config = blind[screen]
                        elif control == "mixture":
                            config = broad[screen]
                        elif control == "matched":
                            config = matched[screen]
                        elif control == "full":
                            config = level * full
                        elif control == "interp":
                            config = interp
                        w, d2 = matrices(m, blocks, out, s, nominal, screen, config)
                        details.append((key, d2, np.linalg.norm(w - ws) / np.linalg.norm(ws)))
                        weighed.append(w)
                    correct, loss = reader.measure(np.asarray(weighed))
                    for i, (policy, d2, rerr) in enumerate(details):
                        rows.append(
                            dict(
                                task=task,
                                seed=seed,
                                training=training,
                                alt=int(alt),
                                u=u,
                                level=level,
                                draw=draw,
                                policy=policy,
                                correct=int(correct[i]),
                                examples=len(reader.y),
                                nll=float(loss[i]),
                                baseline=reader.base_acc,
                                baseline_nll=base_nll,
                                mesh_d2=d2,
                                relative_weight_error=rerr,
                                sensors=sens.count,
                                filter_sha256=stamp,
                                mean_W=power.sum(axis=(1, 2)).mean(),
                                compile_err=compile_err,
                            )
                        )
            print(task, seed, training, int(alt), u, flush=True)
        assert stamp == fingerprint(fixed)
        if mixture:
            assert mixture_stamp == fingerprint(broadband)
            for row in rows:
                if row["alt"] == int(alt):
                    row["mixture_sha256"] = mixture_stamp
    prefix = "mixture" if mixture else "draws"
    write_csv(OUT / f"{prefix}_{task}_{seed}_{training}.csv", rows)


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("task", choices=["digits", "fashion", "har"])
    cli.add_argument("--draws", type=int, default=32)
    cli.add_argument("--workers", type=int, default=3)
    cli.add_argument("--device", choices=["cpu", "mps"], default="cpu")
    cli.add_argument("--mixture", action="store_true")
    args = cli.parse_args()
    if args.mixture and args.task != "digits":
        cli.error("The separate mixture confirmation uses Optdigits.")
    with ProcessPoolExecutor(args.workers) as pool:
        list(
            pool.map(
                run,
                [
                    (args.task, s, tr, args.draws, args.device, args.mixture)
                    for s in SEEDS
                    for tr in ("clean", "noise")
                ],
            )
        )
