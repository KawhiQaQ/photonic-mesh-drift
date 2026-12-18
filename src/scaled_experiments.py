"""Finite-amplitude sweeps with paired layouts, calibration budgets and Haar layers.

From the repository root, run with OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1.
Every raw row is an independent mesh/field draw within its physics setting.
"""

from __future__ import annotations

import argparse
import csv
import hashlib
import json
import os
import time
from concurrent.futures import ProcessPoolExecutor
from functools import lru_cache
from pathlib import Path

import numpy as np

from .mzi import proj_frob_error_sq
from .wave_mesh import DriftField, Mesh, transfer_backend

ROOT = Path(__file__).resolve().parents[1]
OUTPUT = ROOT / "results" / "finite_drift_wave"
KERNELS = ("exp", "gauss", "thermal_k0", "uniform")
SEED = 417251
NSINGLE = 1000
NDEEP = 1000
SHARD = 50


def conditions():
    cells = []
    for n in (64, 128, 256):
        for kernel in KERNELS:
            ratios = {"exp": (0.05, 0.15, 0.3, 0.6, 1.0), "uniform": (np.inf,)}.get(kernel, (0.05, 0.3, 1.0))
            for u in ratios:
                cells.append(("single", n, kernel, u))
    return cells + [("deep", n, "exp", 0.3) for n in (32, 64)]


def protocols(kind, kernel, u):
    if kind == "deep":
        return [("theta", 0.015, "standard", ("bare", "edge2", "mid2"))]
    central = u == 0.3
    budgets = ("bare", "edge2", "mid1", "mid2", "mid4") if central else ("bare", "edge2", "mid2")
    strengths = (
        (0.001, 0.015, 0.05) if central or np.isinf(u) else ((0.001, 0.015) if kernel == "exp" else (0.015,))
    )
    plans = [("theta", s, "standard", budgets) for s in strengths]
    if kernel in ("uniform", "exp"):
        for layout in ("standard", "alternating"):
            plans.append(("phi", 0.015, layout, ("bare", "edge2", "mid2")))
            if central:
                plans.append(("both", 0.015, layout, ("bare", "edge2", "mid2")))
    return plans


def labels(cell):
    kind, _n, k, u = cell
    depths = (8, 16, 32) if kind == "deep" else (1,)
    return [
        (d, ch, s, layout, p)
        for d in depths
        for ch, s, layout, policies in protocols(kind, k, u)
        for p in policies
    ]


@lru_cache(maxsize=2)
def get_mesh(n):
    return Mesh(n)


@lru_cache(maxsize=1)
def get_field(n, k, u):
    return DriftField(get_mesh(n), k, u)


def apply_screen(mesh, blocks, bare, command, sigma):
    phases = {c: sigma * a for c, a in command.items()}
    if not phases:
        return bare
    if set(phases) == {0, mesh.n}:
        return np.exp(1j * phases[0])[:, None] * bare * np.exp(1j * phases[mesh.n])
    return mesh.transfer(blocks, phases)


def trial(mesh, field, cell, rng):
    kind, n, k, u = cell
    plans = protocols(kind, k, u)
    z_theta = field.draw(rng)
    z_phi = field.draw(rng) if any(ch != "theta" for ch, *_ in plans) else np.zeros_like(z_theta)
    zero = np.zeros_like(z_theta)
    prepared = {}
    for ch, _, layout, policies in plans:
        if (ch, layout) in prepared:
            continue
        dt = z_theta if ch in ("theta", "both") else zero
        dp = z_phi if ch in ("phi", "both") else zero
        energy, profile = mesh.responses(dt, dp, layout == "alternating")
        corrected = {p: mesh.calibrate(energy, profile, p, endpoints=kind == "deep") for p in policies}
        prepared[ch, layout] = dt, dp, corrected

    rows = []
    depth = 32 if kind == "deep" else 1
    accum = {}
    for layer in range(1, depth + 1):
        t, phi = mesh.angles(rng)
        ideal = mesh.transfer(mesh.blocks(t, phi))
        if kind == "deep":
            out = np.exp(1j * rng.uniform(0, 2 * np.pi, (n, 1)))
            ideal = out * ideal
            accum["ideal"] = ideal if layer == 1 else ideal @ accum["ideal"]
        for ch, sigma, layout, policies in plans:
            dt, dp, corrected = prepared[ch, layout]
            blocks = mesh.blocks(
                t + sigma * dt, phi, None if ch == "theta" else sigma * dp, layout == "alternating"
            )
            bare = mesh.transfer(blocks)
            for policy in policies:
                cmd, energy, adj = corrected[policy]
                U = apply_screen(mesh, blocks, bare, cmd, sigma)
                if kind == "deep":
                    U = out * U
                    accum[policy] = U if layer == 1 else U @ accum[policy]
                    if layer in (8, 16, 32):
                        d2 = proj_frob_error_sq(accum["ideal"], accum[policy])
                        rows.append((d2, sigma**2 * (layer * energy + 2 * (layer - 1) * adj)))
                else:
                    rows.append((proj_frob_error_sq(ideal, U), sigma**2 * energy))
    values = np.asarray(rows)
    if not (
        np.isfinite(values).all() and np.all(values[:, 0] <= 2 * n + 1e-8) and np.all(values[:, 1] >= -1e-8)
    ):
        raise ArithmeticError("Invalid projective error or quadratic response")
    return values


def cell_id(cell):
    kind, n, k, u = cell
    return f"{kind}_{n}_{k}_{u:g}"


def run_shard(job):
    cell, start, count, cache = job
    path = Path(cache) / f"{cell_id(cell)}_{start}.npz"
    if path.exists():
        return str(path)
    then = time.perf_counter()
    kind, n, k, u = cell
    mesh = get_mesh(n)
    field = get_field(n, k, u)
    data = []
    for index in range(start, start + count):
        rng = np.random.default_rng(
            [SEED, int(kind == "deep"), n, KERNELS.index(k), 65535 if np.isinf(u) else round(100 * u), index]
        )
        data.append(trial(mesh, field, cell, rng))
    tmp = path.with_suffix(f".{os.getpid()}.tmp")
    with tmp.open("wb") as f:
        np.savez(f, values=np.array(data), worker_s=time.perf_counter() - then)
    os.replace(tmp, path)
    return str(path)


def mean_se(v):
    return np.mean(v), np.std(v, ddof=1) / np.sqrt(len(v))


def write_csv(name, rows):
    tmp = OUTPUT / (name + ".tmp")
    with tmp.open("w", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)
    os.replace(tmp, OUTPUT / name)


def collect(cells, cache, wall, workers):
    summary, contrasts, runtime = [], [], []
    raw = {}
    for cell in cells:
        kind, n, k, u = cell
        count = NDEEP if kind == "deep" else NSINGLE
        key = cell_id(cell)
        parts = []
        cpu = 0.0
        for start in range(0, count, SHARD):
            with np.load(cache / f"{key}_{start}.npz") as f:
                parts.append(f["values"])
                cpu += float(f["worker_s"])
        values = np.concatenate(parts)
        names = labels(cell)
        assert values.shape == (count, len(names), 2)
        raw[key] = values
        runtime.append({"cell": key, "trials": count, "worker_seconds": cpu})
        for j, (L, ch, s, layout, p) in enumerate(names):
            lab = {
                "cell": key,
                "N": n,
                "L": L,
                "kernel": k,
                "xi_over_N": u,
                "channel": ch,
                "sigma": s,
                "layout": layout,
                "policy": p,
                "trials": count,
            }
            finite, pred = values[:, j].T
            fm, fs = mean_se(finite)
            qm, qs = mean_se(pred)
            gap, gse = mean_se(finite - pred)
            summary.append(
                dict(
                    **lab,
                    raw_column=j,
                    mean_d2=fm,
                    se_d2=fs,
                    mean_quadratic=qm,
                    se_quadratic=qs,
                    paired_finite_minus_quadratic=gap,
                    se_gap=gse,
                    d2_over_N=fm / n,
                    d2_over_sigma2_N3=fm / (s**2 * n**3),
                    finite_over_quadratic=fm / qm,
                )
            )
            comparisons = []
            if p != "bare":
                comparisons.append(("vs_bare", (L, ch, s, layout, "bare")))
            if p == "mid2":
                comparisons.append(("vs_edge2", (L, ch, s, layout, "edge2")))
            if layout == "alternating":
                comparisons.append(("vs_standard", (L, ch, s, "standard", p)))
            if (L, ch, 0.001, layout, p) in names and s != 0.001:
                comparisons.append(("amplitude_vs_weak", (L, ch, 0.001, layout, p)))
            for typ, ref in comparisons:
                other = values[:, names.index(ref), 0]
                if typ == "amplitude_vs_weak":
                    other = other * (s / ref[2]) ** 2
                diff, se = mean_se(finite - other)
                ratio = fm / other.mean()
                ratio_se = np.std(finite - ratio * other, ddof=1) / (np.sqrt(count) * other.mean())
                contrasts.append(
                    dict(
                        **lab,
                        comparison=typ,
                        mean_difference=diff,
                        se_paired=se,
                        ratio_of_means=ratio,
                        se_ratio_paired=ratio_se,
                    )
                )
    tmp = OUTPUT / "draws.tmp"
    with tmp.open("wb") as f:
        np.savez_compressed(f, **raw)
    os.replace(tmp, OUTPUT / "draws.npz")
    write_csv("summary.csv", summary)
    write_csv("paired_contrasts.csv", contrasts)
    write_csv("timing.csv", runtime)
    (OUTPUT / "run.json").write_text(
        json.dumps(
            {
                "seed": SEED,
                "workers": workers,
                "wall_seconds": wall,
                "trials_per_single_cell": NSINGLE,
                "trials_per_deep_cell": NDEEP,
                "cell_count": len(cells),
                "checkpoint_signature": cache.name,
                "raw_columns": ["finite_d2", "conditional_quadratic_d2"],
                "thread_environment": {
                    v: os.environ.get(v) for v in ("OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS")
                },
            },
            indent=2,
        )
        + "\n"
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workers", type=int, default=4)
    args = parser.parse_args()
    if args.workers < 1:
        parser.error("--workers must be positive")
    transfer_backend()
    OUTPUT.mkdir(exist_ok=True, parents=True)
    source = Path(__file__).parent
    digest = hashlib.sha256(
        b"".join(
            (source / f).read_bytes()
            for f in ("scaled_experiments.py", "wave_mesh.py", "mesh_transfer.cpp", "mzi.py")
        )
    ).hexdigest()[:16]
    cache = OUTPUT / f"shards-{digest}"
    cache.mkdir(exist_ok=True)
    cells = conditions()
    jobs = []
    for cell in cells:
        total = NDEEP if cell[0] == "deep" else NSINGLE
        jobs.extend((cell, i, min(SHARD, total - i), str(cache)) for i in range(0, total, SHARD))
    then = time.perf_counter()
    print(f"{len(cells)} cells, {len(jobs)} shards, checkpoint {cache}", flush=True)
    with ProcessPoolExecutor(args.workers) as pool:
        for i, _ in enumerate(pool.map(run_shard, jobs), 1):
            if i % ((NSINGLE + SHARD - 1) // SHARD) == 0:
                print(
                    f"{i}/{len(jobs)}  {cell_id(jobs[i - 1][0])}  elapsed {time.perf_counter() - then:.1f}s",
                    flush=True,
                )
    collect(cells, cache, time.perf_counter() - then, args.workers)
    print("Saved raw draws, mean errors, paired contrasts and times.", flush=True)


if __name__ == "__main__":
    main()
