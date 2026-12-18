"""Full-cut optimization for the common-mode, Haar-averaged quadratic cost.

For each cut b, orthogonalize the whole cut against the previous cut a.
Earlier cuts drop out by the Markov product rule. Dynamic programming on
these directed edge weights gives the optimum for every sensor-free budget.
The finite-size optimizer uses floating point, with selected comparisons
independently enclosed by screen_certificate.py.
"""
import argparse
from itertools import combinations
from pathlib import Path
import csv

import numpy as np

from .markov import MeshMarkovModel
from .mzi import clements_layout


def cut_covectors(model):
    """Return centered cut covectors. Before centering each rail vector sums to one."""
    n = model.N
    covectors = np.empty((n + 1, n, model.M))
    for c, column in enumerate(model.cols):
        for j, element in column:
            p = element.p
            for cut in range(c + 1):
                covectors[cut, :, j] = model.P[cut][c][:, p:p+2].mean(axis=1)
            for cut in range(c + 1, n + 1):
                covectors[cut, :, j] = model.P[c+1][cut][p:p+2, :].mean(axis=0)
    return covectors - 1 / n


def gains(model, covariance, covectors):
    """First-cut scores and pairwise increments, including singular short gaps."""
    n = model.N
    flat = covectors.reshape(-1, model.M)
    blocks = (flat @ covariance @ flat.T).reshape(n+1, n, n+1, n)
    initial = np.array([np.trace(blocks[a, :, a, :]) for a in range(n+1)])
    edges = np.full((n+1, n+1), -np.inf)
    for a, b in combinations(range(n+1), 2):
        P = model.P[a][b]
        gram = np.eye(n) - P.T @ P
        cross = blocks[b, :, a, :] @ P
        innovation = blocks[b, :, b, :] - cross - cross.T + P.T @ blocks[a, :, a, :] @ P
        vals, vecs = np.linalg.eigh(gram)
        keep = vals > 1e-10
        if np.min(vals) < -1e-10 or np.any((vals > 1e-12) & ~keep):
            raise ArithmeticError("Unresolved rank in the cut innovation")
        modes = vecs[:, keep]
        gain = np.sum(modes * (innovation @ modes) / vals[keep])
        if gain < -1e-8:
            raise ArithmeticError("Negative cut innovation")
        edges[a, b] = max(gain, 0)
    if not np.isfinite(initial).all() or not np.isfinite(edges[np.triu_indices(n+1,1)]).all():
        raise ArithmeticError("Nonfinite admissible gain")
    return initial, edges


def optimal_paths(initial, edges, max_cuts):
    """Yield the best explained variance and one increasing path for every k."""
    if not 1 <= max_cuts <= len(initial):
        raise ValueError("Budget must lie between one and the number of available cuts")
    scores = initial.copy()
    paths = [(j,) for j in range(len(initial))]
    for k in range(1, max_cuts + 1):
        best = int(np.argmax(scores))
        yield scores[best], paths[best]
        if k < max_cuts:
            scores_in = scores[:, None] + edges
            prev = scores_in.argmax(axis=0)
            scores = scores_in.max(axis=0)
            paths = [paths[i] + (j,) for j, i in enumerate(prev)]


def run():
    rows = []
    for n in (8, 12, 16, 24, 28, 32, 36, 40, 48):
        model = MeshMarkovModel(n, *clements_layout(n))
        covectors = cut_covectors(model)
        for kernel in ("exp", "gauss", "thermal_k0"):
            covariance = model.spatial_covariance(0.30 * n, kernel)
            initial, edges = gains(model, covariance, covectors)
            energy = model.eval_error(covariance)
            if n <= 12:
                for k in range(1, 4):
                    for path in combinations(range(n+1), k):
                        predicted = energy - initial[path[0]] - sum(
                            edges[a, b] for a, b in zip(path, path[1:]))
                        K, _, _ = model.screen_residual_kernel(model.full_cut_items(path))
                        np.testing.assert_allclose(predicted, np.sum(K * covariance), atol=2e-9)
            for k, (score, path) in enumerate(optimal_paths(initial, edges, n//2), 1):
                mid = tuple(round((i+0.5) * n / k) for i in range(k))
                midpoint = energy - initial[mid[0]] - sum(edges[a, b] for a, b in zip(mid, mid[1:]))
                residual = energy - score
                if residual < (n//2-k)/30 - 1e-8 or residual > midpoint + 1e-8:
                    raise ArithmeticError("Inconsistent minimum")
                if k == n//2:
                    if path != tuple(range(1, n, 2)) or max(abs(residual), abs(midpoint)) >= 1e-8:
                        raise ArithmeticError("Staggered minimum could not be resolved")
                elif residual <= 1e-9:
                    raise ArithmeticError("Zero before the coverage threshold")
                if k in {2, 3, n//2-1}:
                    K, _, _ = model.screen_residual_kernel(model.full_cut_items(path))
                    np.testing.assert_allclose(residual, np.sum(K*covariance), atol=2e-8)
                # Exact coverage is known independently. Retain the cancellation
                # errors for the two computed zeros in the final columns.
                rows.append(dict(N=n, kernel=kernel, u=0.3, k=k,
                                 minimum=0.0 if k == n//2 else residual,
                                 midpoint=0.0 if k == n//2 else midpoint,
                                 optimal_cuts=" ".join(map(str,path)),
                                 raw_minimum=residual, raw_midpoint=midpoint))
        print(f"Checked N={n} for three kernels", flush=True)
    output = Path(__file__).resolve().parents[1] / "results" / "optimal_full_screens.csv"
    output.parent.mkdir(exist_ok=True)
    with output.open("w", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)


def compare(n, kernel, u):
    """Compare two port screens, rounded midpoints and the optimum."""
    model = MeshMarkovModel(n, *clements_layout(n))
    covariance = model.spatial_covariance(u * n, kernel)
    initial, edges = gains(model, covariance, cut_covectors(model))
    score, optimum = list(optimal_paths(initial, edges, 2))[-1]
    energy = model.eval_error(covariance)
    mids = (round(n / 4), round(3 * n / 4))
    print(f"N={n}, {kernel}, xi/N={u:g}")
    for label, cuts in (("Ports", (0, n)), ("Midpoints", mids), ("Optimal", optimum)):
        a, b = cuts
        cost = energy - initial[a] - edges[a, b]
        if label == "Optimal":
            np.testing.assert_allclose(cost, energy - score, atol=1e-8)
        gram, _, _ = model.screen_residual_kernel(model.full_cut_items(cuts))
        np.testing.assert_allclose(cost, np.sum(gram * covariance), atol=1e-8)
        print(f"{label:<10} {str(cuts):<12} {cost:.6f}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="Two-screen comparison or full placement sweep")
    parser.add_argument("--sweep", action="store_true", help="Run the paper grid through N=48")
    parser.add_argument("--width", type=int, default=32, help="Even mesh width for the comparison")
    parser.add_argument("--kernel", choices=("exp", "gauss", "thermal_k0"), default="gauss")
    parser.add_argument("--u", type=float, default=0.30, help="Correlation length divided by width")
    args = parser.parse_args()
    if args.sweep:
        run()
    else:
        if args.width < 4 or args.width % 2 or not 0 < args.u < np.inf:
            parser.error("The comparison requires even width >= 4 and positive finite u")
        compare(args.width, args.kernel, args.u)
