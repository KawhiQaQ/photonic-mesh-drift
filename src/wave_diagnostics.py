"""Two finite-size diagnostics: matched nonlinear drive and the layout crossover."""

import argparse
import itertools
import os
import time
from concurrent.futures import ProcessPoolExecutor

import numpy as np
from scipy.optimize import brentq
from scipy.special import k0

from .markov import MeshMarkovModel
from .mzi import clements_layout, proj_frob_error_sq
from .scaled_experiments import (
    OUTPUT,
    SEED,
    apply_screen,
    get_field,
    get_mesh,
    mean_se,
    trial,
    write_csv,
)


def phase_layout_roots(n):
    """Quadratic alternating-minus-standard mean after two boundary screens."""
    delta_K = None
    for alternate in (False, True):
        gates, d = clements_layout(n, alternate)
        dense = MeshMarkovModel(n, gates, d)
        residual, _, _ = dense.screen_residual_kernel(dense.full_cut_items((0, n)), "phi")
        if alternate:
            delta_K += residual
        else:
            delta_K = -residual
    # Sum coefficients at identical squared lattice distances once.
    squared = np.rint(dense.dist**2).astype(int)
    weight = np.bincount(squared.ravel(), weights=delta_K.ravel())
    lag = np.sqrt(np.arange(len(weight))) / n

    def difference(u):
        return weight @ np.exp(-lag / u)

    grid = np.geomspace(1.0, 1e6, 200)
    brackets = [(a, b) for a, b in itertools.pairwise(grid) if difference(a) * difference(b) < 0]
    if len(brackets) != 1:
        raise ArithmeticError(f"Expected one detected sign change on scan grid, found {brackets}")
    return brentq(difference, *brackets[0]), difference(np.inf)


def crossover(n):
    then = time.perf_counter()
    root, uniform = phase_layout_roots(n)
    mesh = get_mesh(n)
    xy = np.column_stack((mesh.col, mesh.port))
    dist = np.hypot(xy[:, 0, None] - xy[:, 0], xy[:, 1, None] - xy[:, 1]) / n
    zero = np.zeros(len(mesh.port))
    results = []
    raw = []
    for j, mult in enumerate((0.5, 1.0, 2.0)):
        u = root * mult
        chol = np.linalg.cholesky(np.exp(-dist / u))
        draws = []
        for i in range(1000):
            rng = np.random.default_rng([SEED, 29, n, j, i])
            field = chol @ rng.standard_normal(len(zero))
            t, p = mesh.angles(rng)
            ideal = mesh.transfer(mesh.blocks(t, p))
            obs = []
            for alt in (False, True):
                E, profile = mesh.responses(zero, field, alt)
                cmd, q, _ = mesh.calibrate(E, profile, "edge2")
                B = mesh.blocks(t, p, 0.015 * field, alt)
                bare = mesh.transfer(B)
                actual = apply_screen(mesh, B, bare, cmd, 0.015)
                obs.extend((proj_frob_error_sq(ideal, actual), q * 0.015**2))
            draws.append(obs)
        values = np.array(draws)
        std, qstd, alt, qalt = values.T
        delta, se = mean_se(alt - std)
        quad, se_q = mean_se(qalt - qstd)
        results.append(
            {
                "N": n,
                "sigma": 0.015,
                "xi_over_N": u,
                "quadratic_root": root,
                "uniform_quad_difference": uniform,
                "trials": len(std),
                "standard_d2": std.mean(),
                "alternating_d2": alt.mean(),
                "paired_difference": delta,
                "se_paired": se,
                "ratio": alt.mean() / std.mean(),
                "paired_quadratic_difference": quad,
                "se_quadratic": se_q,
            }
        )
        raw.append(values)
    return results, np.array(raw), time.perf_counter() - then


def collapse(job):
    n, k, start = job
    mesh = get_mesh(n)
    field = get_field(n, k, 0.3)
    k_id = ("exp", "gauss", "thermal_k0").index(k)
    # For thermal E scales as N^3 / D_N, with D_N=K0(a/xi).
    D = k0(0.5 / (0.3 * n)) if k == "thermal_k0" else 1.0
    zero = np.zeros(len(mesh.port))
    values = []
    for i in range(start, start + 50):
        rng = np.random.default_rng([SEED, 37, n, k_id, i])
        z = field.draw(rng)
        t, p = mesh.angles(rng)
        ideal_blocks = mesh.blocks(t, p)
        ideal = mesh.transfer(ideal_blocks)
        E, profile = mesh.responses(z, zero, False)
        E -= 0.5 * (z @ z)  # Common-mode generator Pi/2 omits the local single-arm floor.
        controls = [mesh.calibrate(E, profile, name) for name in ("bare", "mid2", "mid4")]
        obs = []
        for x in (0.5, 2.0, 6.0):
            sigma = x * np.sqrt(D) / n
            blocks = ideal_blocks * np.exp(0.5j * sigma * z)[:, None]
            bare = mesh.transfer(blocks)
            for cmd, q, _ in controls:
                U = apply_screen(mesh, blocks, bare, cmd, sigma)
                obs.append((proj_frob_error_sq(ideal, U) / n, sigma * sigma * q / n))
        values.append(obs)
    return np.array(values)


def write_archive(name, data):
    tmp = OUTPUT / (name + ".tmp")
    with tmp.open("wb") as f:
        np.savez_compressed(f, **data)
    os.replace(tmp, OUTPUT / name)


def thermal_batch(job):
    u, start = job
    n = 256
    mesh = get_mesh(n)
    field = get_field(n, "thermal_k0", u)
    cell = ("single", n, "thermal_k0", u)
    values = []
    for index in range(start, start + 50):
        rng = np.random.default_rng([SEED, 41, n, round(100 * u), index])
        values.append(trial(mesh, field, cell, rng))
    return np.array(values)


def thermal_refinement(pool):
    rows, archive = [], {}
    for u in (0.6, 0.8, 1.5, 3.0):
        t0 = time.perf_counter()
        data = np.concatenate(list(pool.map(thermal_batch, [(u, i) for i in range(0, 1000, 50)])))
        archive[f"thermal_{u:g}"] = data
        elapsed = time.perf_counter() - t0
        for j, policy in enumerate(("bare", "edge2", "mid2")):
            finite, quadratic = data[:, j].T
            mean, se = mean_se(finite)
            rows.append(
                {
                    "N": 256,
                    "L": 1,
                    "kernel": "thermal_k0",
                    "xi_over_N": u,
                    "sigma": 0.015,
                    "channel": "theta",
                    "layout": "standard",
                    "policy": policy,
                    "trials": len(finite),
                    "raw_column": j,
                    "mean_d2": mean,
                    "se_d2": se,
                    "d2_over_N": mean / 256,
                    "mean_quadratic": quadratic.mean(),
                    "cell_wall_seconds": elapsed,
                }
            )
        print(f"Thermal refinement u={u:g}, 1000 trials, seconds={elapsed:.1f}", flush=True)
    write_csv("thermal_peak.csv", rows)
    write_archive("thermal_peak_draws.npz", archive)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workers", type=int, default=3)
    parser.add_argument(
        "--thermal-only", action="store_true", help="Run only the longer-range thermal follow-up."
    )
    args = parser.parse_args()
    OUTPUT.mkdir(parents=True, exist_ok=True)
    if args.thermal_only:
        with ProcessPoolExecutor(args.workers) as pool:
            thermal_refinement(pool)
        return
    timing = []
    with ProcessPoolExecutor(args.workers) as pool:
        rows, curves = [], {}
        for n, (rr, raw, elapsed) in zip((32, 64), pool.map(crossover, (32, 64))):
            timing.append(
                {
                    "diagnostic": "boundary_crossover",
                    "N": n,
                    "kernel": "exp",
                    "seconds": elapsed,
                    "basis": "worker",
                }
            )
            rows.extend(rr)
            curves[f"crossover_{n}"] = raw
            print(
                f"Crossover N={n}, root={rr[0]['quadratic_root']:.4g}, worker seconds={elapsed:.1f}",
                flush=True,
            )
        write_csv("layout_crossover.csv", rows)
        summary = []
        for n in (64, 128, 256):
            for k in ("exp", "gauss", "thermal_k0"):
                t0 = time.perf_counter()
                raw = np.concatenate(list(pool.map(collapse, [(n, k, i) for i in range(0, 1000, 50)])))
                curves[f"collapse_{n}_{k}"] = raw
                D = k0(0.5 / (0.3 * n)) if k == "thermal_k0" else 1.0
                for i, x in enumerate((0.5, 2.0, 6.0)):
                    for j, policy in enumerate(("bare", "mid2", "mid4")):
                        actual, q = raw[:, 3 * i + j].T
                        mean, se = mean_se(actual)
                        gap, gse = mean_se(actual - q)
                        summary.append(
                            {
                                "N": n,
                                "kernel": k,
                                "xi_over_N": 0.3,
                                "D_N": D,
                                "scaled_drive": x,
                                "sigma": x * np.sqrt(D) / n,
                                "policy": policy,
                                "trials": len(raw),
                                "raw_column": 3 * i + j,
                                "d2_over_N": mean,
                                "se_d2_over_N": se,
                                "quad_over_N": q.mean(),
                                "paired_gap": gap,
                                "se_paired_gap": gse,
                                "finite_over_quadratic": mean / q.mean(),
                            }
                        )
                sec = time.perf_counter() - t0
                timing.append(
                    {"diagnostic": "common_mode", "N": n, "kernel": k, "seconds": sec, "basis": "wall"}
                )
                print(f"Common mode N={n}, {k}, 1000 trials, seconds={sec:.1f}", flush=True)
        thermal_refinement(pool)
    write_csv("diagnostic_timing.csv", timing)
    write_csv("common_mode_collapse.csv", summary)
    write_archive("diagnostic_draws.npz", curves)


if __name__ == "__main__":
    main()
