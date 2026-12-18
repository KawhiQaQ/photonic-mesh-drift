"""Separate normalized cutoff, finite mesh and finite drive at two full screens.

Accumulate the uncentered Gram by displacement within each cut interval.
Endpoint capture uses the autocorrelations of the whitened cut covectors.
No periodic covariance, path sampling or M-by-M Gram is required.
"""
from pathlib import Path
import csv

import numpy as np
from scipy.fft import rfft2, irfft2
from scipy.linalg.blas import dgemm
from scipy.special import k0

from .wave_mesh import Mesh, mix


def segment(mesh, a, b):
    n, h = mesh.n, b - a
    columns = mesh.columns[a:b]
    gram = np.zeros((h, n))
    start = columns[0][0].start
    stop = columns[-1][0].stop
    left = np.zeros((n, stop - start))
    right = np.zeros_like(left)
    # Raw ray overlaps tabulated by absolute time lag and height difference.
    for i, (sl, p, _) in enumerate(columns):
        gram[0, 0] += len(p) / 2
        rays = np.zeros((len(p), n))
        rays[np.arange(len(p)), p] = rays[np.arange(len(p)), p+1] = .5
        for j in range(i + 1, h):
            _, q, bar = columns[j]
            weights = rays[:, q] + rays[:, q+1]  # two time orderings
            dist = np.abs(p[:, None] - q)
            gram[j-i] += np.bincount(dist.ravel(), weights.ravel(), minlength=n)
            mix(rays, q, bar)
    # Each column has the same gate reward immediately before and after the pair.
    for dest, seq in ((left, columns), (right, reversed(columns))):
        transition = np.eye(n)
        for sl, p, bar in seq:
            dest[:, sl.start-start:sl.stop-start] = (transition[:, p]+transition[:, p+1])/2
            mix(transition, p, bar)
    if a == 0 or b == n:
        features = right if a == 0 else left
    else:
        transition = mesh.segment(a, b)
        G = np.block([[np.eye(n), transition], [transition.T, np.eye(n)]])
        d, Q = np.linalg.eigh(G)
        keep = d > 1e-10
        if (d < -1e-10).any() or ((d > 1e-12) & ~keep).any():
            raise ArithmeticError("Uncertain endpoint Gram rank")
        features = dgemm(1., Q[:, keep].T / np.sqrt(d[keep, None]), np.vstack((left, right)))
    if not np.isfinite(features).all():
        raise ArithmeticError("Nonfinite whitened responses")
    rows, cols = mesh.col[start:stop]-a, mesh.port[start:stop]
    power = np.zeros((2*h, n+1))
    for i in range(0, len(features), 16):
        batch = features[i:i+16]
        image = np.zeros((len(batch), 2*h, 2*n))
        image[:, rows, cols] = batch
        power += (np.abs(rfft2(image))**2).sum(axis=0)
    corr = irfft2(power)
    # Fold negative lags onto their positive counterparts after zero padding.
    corr[1:h, :] += corr[:h:-1, :]
    corr[:, 1:n] += corr[:, :n:-1]
    return gram - corr[:h, :n]


def evaluate(n):
    mesh = Mesh(n)
    cuts = mesh.cuts["mid2"]
    times = (0, *cuts, n)
    coeff = np.zeros((n, n))
    for a, b in zip(times, times[1:]):
        coeff[:b-a] += segment(mesh, a, b)
    if n <= 32:
        from .markov import MeshMarkovModel
        model = MeshMarkovModel(n, mesh.gates, n)
        residual, _, _ = model.screen_residual_kernel(model.full_cut_items(cuts))
        dt = np.abs(mesh.col[:, None] - mesh.col)
        dy = np.abs(mesh.port[:, None] - mesh.port)
        ref = np.bincount((dt*n + dy).ravel(), residual.ravel(), minlength=n*n)
        np.testing.assert_allclose(coeff, ref.reshape(n, n), atol=2e-9)
    r2 = np.arange(n)**2
    values = []
    for baseline in (64, 128, 256):
        a = .5*n / baseline
        G = k0(np.sqrt(r2[:, None] + r2[None, :] + a*a)/(.30*n))
        projected = 36 * np.sum(coeff*G) / n**3
        values.append(projected)
        yield dict(N=n, fixed_ratio_reference=baseline, cutoff=a, u=.3,
                   scaled_drive=6, quadratic=projected)
    if not (0 <= values[0] <= values[1] <= values[2]):
        raise ArithmeticError("Cutoff monotonicity failed")


if __name__ == "__main__":
    out = Path(__file__).resolve().parents[1] / "results"
    out.mkdir(exist_ok=True)
    rows = []
    for n in (8, 16, 32, 64, 128, 256):
        records = list(evaluate(n))
        print(n, [round(r["quadratic"], 8) for r in records], flush=True)
        if n >= 64:
            rows.extend(records)
    with (out/"thermal_width.csv").open("w", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)
