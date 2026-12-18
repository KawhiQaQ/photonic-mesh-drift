"""Additional single-arm propagation samples for the range and amplitude sweeps.

Run with python -m src.wave_refinement --workers 5. Set the BLAS thread count
to one per worker. The original data are read only. No screen is fitted here.
"""
import argparse
import csv
from concurrent.futures import ProcessPoolExecutor
from functools import lru_cache

import numpy as np
from .scaled_experiments import KERNELS, SEED, OUTPUT, get_mesh, write_csv
from .wave_mesh import DriftField, transfer_backend
from .mzi import proj_frob_error_sq

RANGES = (.05, .10, .15, .20, .25, .30, .40, .60, .80, 1., 1.5)
AMPLITUDES = (.001, .002, .004, .008, .012, .015, .020, .025, .032, .040, .050)
DRAWS = 1000
BATCH = 50


@lru_cache(maxsize=1)
def field(n, k, u):
    return DriftField(get_mesh(n), k, u)


def batch(job):
    n, k, u, panel, offset = job
    mesh = get_mesh(n)
    drift = field(n, k, u)
    amplitudes = AMPLITUDES if panel == 'b' else (.015,)
    rows = np.empty((BATCH, len(amplitudes)))
    for j in range(BATCH):
        # Reuse the exact seed schedule and order of random draws in
        # scaled_experiments.trial, including its unused external field.
        rng = np.random.default_rng([SEED, 0, n, KERNELS.index(k), round(100*u), offset+j])
        z = drift.draw(rng)
        if k == "exp":
            drift.draw(rng)
        theta, phi = mesh.angles(rng)
        ideal = mesh.transfer(mesh.blocks(theta, phi))
        for l, sigma in enumerate(amplitudes):
            actual = mesh.transfer(mesh.blocks(theta + sigma * z, phi))
            rows[j, l] = proj_frob_error_sq(ideal, actual)
    if not np.isfinite(rows).all() or rows.min() < 0 or rows.max() > 2*n+1e-8:
        raise ArithmeticError('Invalid optical distance')
    return rows


def ratios(values, predicted):
    ratio = values.mean() / predicted.mean()
    se = (values - ratio * predicted).std(ddof=1) / (np.sqrt(len(values)) * predicted.mean())
    return float(ratio), float(se)


def run(workers):
    transfer_backend()
    with (OUTPUT / "summary.csv").open() as f:
        base = [x for x in csv.DictReader(f) if x["policy"] == "bare" and
                x["channel"] == "theta" and x["L"] == "1"]
    with (OUTPUT / "thermal_peak.csv").open() as f:
        prior = base + [x for x in csv.DictReader(f) if x["policy"] == "bare"]
    observed = {(x["kernel"], float(x["xi_over_N"])) for x in prior
                if int(x["N"]) == 256 and float(x["sigma"]) == .015}
    cells = [(n, "exp", .3, "b") for n in (64, 128, 256)]
    cells += [(256, k, u, "a") for k in KERNELS[:3] for u in RANGES
              if (k, u) not in observed]
    out, summary = {}, []
    with ProcessPoolExecutor(workers) as pool, np.load(OUTPUT / "draws.npz") as raw:
        for n, k, u, panel in cells:
            jobs = [(n, k, u, panel, off) for off in range(0, DRAWS, BATCH)]
            vals = np.concatenate(list(pool.map(batch, jobs)))
            key = f"{panel}_{n}_{k}_{u:g}"
            out[key] = vals
            if panel == "b":
                original = {float(x["sigma"]): raw[x["cell"]][:, int(x["raw_column"]), :]
                            for x in base if int(x["N"]) == n and x["kernel"] == k and
                            float(x["xi_over_N"]) == u}
                assert set(original) == {.001, .015, .05}
                for sigma, old in original.items():
                    np.testing.assert_allclose(vals[:, AMPLITUDES.index(sigma)], old[:, 0],
                                               rtol=1e-9, atol=1e-10)
                # The program-averaged tangent is homogeneous of degree two in drive.
                quad = original[.015][:, 1, None] * (np.array(AMPLITUDES) / .015)**2
                for sigma, old in original.items():
                    np.testing.assert_allclose(quad[:, AMPLITUDES.index(sigma)], old[:, 1])
                out[key + "_quadratic"] = quad
            for j, s in enumerate(AMPLITUDES if panel == "b" else (.015,)):
                x = vals[:, j]
                ratio, se = ratios(x, quad[:, j]) if panel == "b" else ("", "")
                summary.append(dict(panel=panel, cell=key, raw_column=j, N=n, kernel=k,
                                    xi_over_N=u, sigma=s, trials=DRAWS, d2_over_N=x.mean()/n,
                                    se_d2=x.std(ddof=1)/np.sqrt(DRAWS),
                                    finite_over_quadratic=ratio, se_ratio=se))
            print(key, vals.shape, np.round(vals.mean(0)/n, 5), flush=True)
    path = OUTPUT / "wave_refinement.npz"
    with path.with_suffix(".tmp").open("wb") as f:
        np.savez_compressed(f, **out)
    path.with_suffix(".tmp").replace(path)
    write_csv("wave_refinement.csv", summary)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workers", type=int, default=5)
    run(parser.parse_args().workers)
