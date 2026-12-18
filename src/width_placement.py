"""Additional widths for Figs. 3 and 5. Compute all budgets in one DP per kernel.

We check each plotted minimum against the independent sum over open gaps.
Run from the project root with python -m src.width_placement.
"""
import csv
from pathlib import Path
import numpy as np
from scipy.special import k0
from .screen_optimum import cut_covectors, gains, optimal_paths
from .thermal_width import segment
from .wave_mesh import Mesh
from .markov import MeshMarkovModel


def compute(n):
    mesh = Mesh(n)
    model = MeshMarkovModel(n, mesh.gates, mesh.depth)
    vectors = cut_covectors(model)
    lag = np.hypot(np.arange(n)[:, None], np.arange(n))
    length = .30*n
    radial = {"exp": np.exp(-lag/length), "gauss": np.exp(-.5*(lag/length)**2),
              "thermal_k0": k0(np.hypot(lag, .5)/length)/k0(.5/length)}
    cache = {}

    def gap_cost(path, field):
        if not (0 < path[0] and path[-1] < n):
            raise ValueError("Gap validation here requires interior screens")
        total = 0.
        for a, b in zip((0, *path), (*path, n)):
            if (a,b) not in cache:
                cache[a,b] = segment(mesh,a,b)
            total += np.sum(radial[field][:b-a] * cache[a,b])
        return total

    for field in radial:
        covariance = model.spatial_covariance(length, field)
        initial, edges = gains(model, covariance, vectors)
        energy = model.eval_error(covariance)
        # DP subtracts two O(N^3) totals. Measure roundoff against that scale.
        # Use the local gap contraction for plotted values near coverage.
        tol = 1e-10 * energy
        for k, (score, path) in enumerate(optimal_paths(initial, edges, n//2), 1):
            mid = tuple(round((i+.5)*n/k) for i in range(k))
            midcost = energy - initial[mid[0]] - sum(edges[a,b] for a,b in zip(mid,mid[1:]))
            minimum = energy - score
            if minimum < (n//2-k)/30 - tol or minimum > midcost + tol:
                raise ArithmeticError("Bounds on residual violated")
            if k == n//2:
                assert path == tuple(range(1,n,2)) and max(abs(minimum),abs(midcost)) < tol
            checked = k == 2 or 0 <= n//2-k <= n//8
            if checked:
                direct = gap_cost(path, field)
                np.testing.assert_allclose(minimum, direct, rtol=0, atol=tol)
                if k == 2:
                    np.testing.assert_allclose(midcost, gap_cost(mid, field), rtol=0, atol=tol)
            if not checked:
                continue
            assert direct >= (n//2-k)/30 - 2e-8
            if k==n//2:
                assert abs(direct) < 2e-8
            yield dict(N=n, kernel=field, u=.30, k=k, minimum=0. if k==n//2 else direct,
                       midpoint=0. if k==n//2 else midcost, optimal_cuts=' '.join(map(str,path)),
                       raw_minimum=minimum, raw_midpoint=midcost, gap_check=direct, uncorrected=energy)
        print(n, field, "verified", flush=True)


def main():
    rows = [row for n in (64,80,96) for row in compute(n)]
    out = Path(__file__).resolve().parents[1]/"results"/"width_placement.csv"
    out.parent.mkdir(exist_ok=True)
    with out.with_suffix(".tmp").open("w", newline="") as f:
        w=csv.DictWriter(f,fieldnames=list(rows[0]))
        w.writeheader()
        w.writerows(rows)
    out.with_suffix(".tmp").replace(out)


if __name__ == "__main__":
    main()
