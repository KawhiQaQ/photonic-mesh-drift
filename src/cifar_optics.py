"""Deploy CIFAR residual convolutions. Each kernel offset uses a signed SVD pair.
The frozen estimator uses only its own sensors. Arrays of effective convolutions in
the external cache let the slow network pass be replayed separately.
"""

import argparse
import csv
import hashlib
import time
from pathlib import Path

import numpy as np

from .blind_transfer import matrices
from .cifar_resnet import DATA, OUT, SEEDS
from .soi_heat import (
    PHASE_PER_K,
    Sensors,
    bypass_phases,
    chip,
    heat_blocks,
    rails_at_gates,
)
from .soi_inference import FixedSensorCommands, batch_commands, compiled, program
from .soi_operator import NOISE_K, draw_field
from .wave_mesh import Mesh

CACHE = DATA / "resnet_optics"
CACHE.mkdir(exist_ok=True, parents=True)
N = 64
DRAWS = 32
BASE = 36120181
LEVELS = ((0.30, 0.02), (0.30, 0.005), (0.30, 0.01), (0.30, 0.04), (0.08, 0.02))
CORE = ("off", "bare", "port", "interior", "full")


def pack(w):
    n = w.shape[1]
    assert w.shape[1:] == (n, n, 3, 3)
    return w.transpose(0, 3, 4, 1, 2).reshape(-1, n, n)


def unpack(w):
    n = w.shape[1]
    return w.reshape(-1, 3, 3, n, n).transpose(0, 3, 4, 1, 2)


def name_of(seed, tr, u, level):
    return f"{seed}_{tr}_u{round(100 * u)}_d{round(1000 * level)}"


def variants(u, level):
    # Tracked bare is the placement baseline. Off uses neither screens nor LO tracking.
    return CORE + (("fixed_mid",) if level == 0.02 and u == 0.30 else ())


def calibration_geometry(m, stack, sensors):
    """Same linear response as SensorFilter. Chunk source impulses to bound memory."""
    N = m.n
    c = np.r_[2 * m.col, 2 * m.col + 1]
    r = np.r_[m.port, m.port + m.odd]
    A, M = [], []
    for first in range(0, len(c), 96):
        sl = slice(first, first + 96)
        b = len(c[sl])
        basis = np.zeros((b, 2 * N, N))
        basis[np.arange(b), c[sl], r[sl]] = 1.0
        avg, point = stack.temperature(basis)
        command = batch_commands(m, avg, True)
        z = PHASE_PER_K * avg.sum((1, 2))[:, None] / N
        A.append(np.column_stack((command["edge2"].reshape(b, -1), command["mid2"].reshape(b, -1), z)))
        M.append(point[:, sensors.x[:, None], sensors.y].reshape(b, -1))
    return c, r, np.vstack(A), np.vstack(M)


def frozen(geometry, power):
    N = power.shape[-1]
    c, r, response, measurement = geometry

    # Exact separable Gaussian action on the occupied grid at nominal (2%, .30).
    def kernel(n):
        x = np.arange(n)
        return np.exp(-0.5 * ((x[:, None] - x) / (n * 0.30)) ** 2)

    kx, ky = kernel(2 * N), kernel(N)
    maps = []
    for j, scale in enumerate(power[:, c, r]):
        a = np.zeros((measurement.shape[1], 2 * N, N))
        a[:, c, r] = scale * 0.02**2 * measurement.T
        cross = ((kx @ a @ ky)[:, c, r] * scale).T
        if j == 0:
            check = np.arange(len(c)) if N <= 64 else np.linspace(0, len(c) - 1, 64, dtype=int)
            d2 = ((c[check, None] - c) / (2 * N)) ** 2 + ((r[check, None] - r) / N) ** 2
            original = scale[check, None] * (
                np.exp(-0.5 * d2 / 0.30**2) @ ((0.02**2 * scale)[:, None] * measurement)
            )
            np.testing.assert_allclose(cross[check], original, rtol=1e-10, atol=1e-15)
        gram = measurement.T @ cross + NOISE_K**2 * np.eye(measurement.shape[1])
        maps.append(np.linalg.solve(gram, cross.T @ response))
    v = np.array(maps)
    fixed = FixedSensorCommands(
        {
            "edge2": v[:, :, : 2 * N].reshape(len(v), -1, 2, N),
            "mid2": v[:, :, 2 * N : -1].reshape(len(v), -1, 2, N),
            "reference": v[:, :, -1:, None],
        }
    )
    return fixed, hashlib.sha256(v.tobytes()).hexdigest()


def gram(m, key):
    N = m.n
    a, b = m.cuts[key]
    p = m.segment(a, b)
    return np.block([[np.eye(N), p], [p.T, np.eye(N)]]) - 1 / N


def projected_gain(m, key, full, cmd):
    """Reduction relative to bare in the averaged, centered quadratic response per mode."""
    if key == "bare":
        return 0.0, 0.0
    g = gram(m, key)

    def norm(a):
        a = a.reshape(len(a), -1)
        return float(((a @ g) * a).sum() / (len(a) * m.n))

    penalty = norm(cmd - full)
    assert penalty > -1.0e-10
    return norm(full) - penalty, penalty


def temperature(stack, sens, u, power, draw):
    # One package field shared by 72 meshes plus an independent local field per mesh.
    N = power.shape[-1]
    rng = np.random.default_rng(BASE + draw + (0 if N == 64 else 100000))
    field = (draw_field(rng, N, u, 1) + draw_field(rng, N, u, len(power))) / np.sqrt(2)
    avg, point = stack.temperature(field * power, point_fraction=0.75)
    read = point[:, sens.x[:, None], sens.y]
    return avg, read, rng.normal(0.0, NOISE_K, read.shape)


def compile_weights(m, w):
    ws = pack(w)
    np.testing.assert_array_equal(unpack(ws), w)
    t, p, d, s, err = compiled(m, ws)
    nominal = np.array([diag * m.transfer(m.blocks(a, b)) for a, b, diag in zip(t, p, d)])
    approx = (nominal[::2] * s[:, None, :]) @ nominal[1::2]
    np.testing.assert_allclose(ws, approx, atol=2e-9, rtol=0.0)
    return t, p, d, s, err, nominal


def deploy(m, stack, sens, geometry, seed, tr, grid, start, count):
    N = m.n
    tic = time.monotonic()
    w = np.load(OUT / f"conv_{seed}_{tr}.npy")
    t, p, d, s, err, nominal = compile_weights(m, w)
    power = program(m, t, p, True)
    fixed, stamp = frozen(geometry, power)
    print("Compiled", seed, tr, "unitary error", err, "seconds", time.monotonic() - tic, flush=True)
    for u, level in grid:
        tag = name_of(seed, tr, u, level)
        suffix = "" if not start else f"_extra{start}"
        target = CACHE / (tag + suffix + ".npy")
        policies = variants(u, level)
        cache = np.lib.format.open_memmap(
            str(target) + ".part", mode="w+", dtype="float32", shape=(count, len(policies), *w.shape)
        )
        rows = []
        for draw in range(start, start + count):
            avg, read, noise = temperature(stack, sens, u, power, draw)
            avg *= level
            blind = fixed(level * read + noise)
            full = batch_commands(m, avg, True)
            true = PHASE_PER_K / N * avg.sum((1, 2)).reshape(-1, 2).sum(1)
            lo = blind["reference"].reshape(-1, 2).sum(1)
            blocks = [
                heat_blocks(m, tt, pp, rr, idle)
                for tt, pp, idle, *rr in zip(t, p, bypass_phases(m, avg), *rails_at_gates(m, avg))
            ]
            transfers = {}
            for i, policy in enumerate(policies):
                key = {"off": "bare", "bare": "bare", "port": "edge2"}.get(policy, "mid2")
                config = (full if policy == "full" else blind).get(key)
                phase = (
                    true
                    if policy == "full"
                    else (np.zeros_like(true) if policy in ("off", "fixed_mid") else lo)
                )
                if config is not None:
                    assert abs(config.sum(-1)).max() < 1e-7
                label = key, policy == "full"
                if label not in transfers:
                    transfers[label] = matrices(m, blocks, d, s, nominal, key, config)
                raw, d2 = transfers[label]
                effective = unpack((raw * np.exp(-1j * phase[:, None, None])).real)
                rel = np.linalg.norm(effective - w) / np.linalg.norm(w.astype(float))
                cache[draw - start, i] = effective
                gain, penalty = projected_gain(m, key, full.get(key), config)
                rows.append(
                    {
                        "seed": seed,
                        "training": tr,
                        "u": u,
                        "level": level,
                        "draw": draw,
                        "policy": policy,
                        "d2_per_mode": d2,
                        "relative_conv_error": rel,
                        "predicted_gain": gain,
                        "estimation_penalty": penalty,
                        "lo_residual_rms": np.sqrt(np.mean((phase - true) ** 2)),
                        "compile_error": err,
                        "filter_sha256": stamp,
                    }
                )
            if draw == start:
                print(tag, "first draw", [round(z["d2_per_mode"], 4) for z in rows], flush=True)
        cache.flush()
        del cache
        with (OUT / f"optics_{tag}{suffix}.csv").open("w", newline="") as file:
            writer = csv.DictWriter(file, fieldnames=list(rows[0]))
            writer.writeheader()
            writer.writerows(rows)
        Path(str(target) + ".part").replace(target)
        print(tag, "elapsed", round(time.monotonic() - tic, 2), flush=True)


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--seeds", type=int, nargs="+", default=SEEDS)
    ap.add_argument("--train", nargs="+", default=["clean", "noise"])
    ap.add_argument("--start", type=int, default=0)
    ap.add_argument("--draws", type=int, default=DRAWS)
    ap.add_argument("--nominal-only", action="store_true")
    args = ap.parse_args()
    m = Mesh(N)
    stack, sens = chip(N), Sensors(N, 2 * N)
    geometry = calibration_geometry(m, stack, sens)
    print("basis ready", sens.count, flush=True)
    for seed in args.seeds:
        for tr in args.train:
            deploy(
                m,
                stack,
                sens,
                geometry,
                seed,
                tr,
                LEVELS[:1] if args.nominal_only else LEVELS,
                args.start,
                args.draws,
            )
