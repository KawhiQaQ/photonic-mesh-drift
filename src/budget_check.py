"""Quadratic gap calculation at rounded midpoints, independent of the DP."""
from pathlib import Path
import csv
import numpy as np
from scipy.special import k0

from .thermal_width import segment
from .wave_mesh import Mesh

OUTPUT = Path(__file__).resolve().parents[1]/"results"


def budgets(n, ks):
    mesh = Mesh(n)
    lag = np.hypot(np.arange(n)[:, None], np.arange(n))
    z = lag/(.30*n)
    kernels = {"exp":np.exp(-z), "gauss":np.exp(-.5*z**2),
               "thermal_k0":k0(np.hypot(lag,.5)/(.30*n))/k0(.5/(.30*n))}
    for k in ks:
        cuts = (0, *(round((i+.5)*n/k) for i in range(k)), n)
        table = np.zeros((n,n))
        for a,b in zip(cuts, cuts[1:]):
            table[:b-a] += segment(mesh, a, b)
            mesh._segments.clear()
        if not np.isfinite(table).all():
            raise ArithmeticError("Nonfinite autocorrelation")
        H = n/k
        for name, C in kernels.items():
            response = float(np.sum(C*table))
            if response+1e-7 < (n/2-k)/30:
                raise ArithmeticError("Dissipation floor violated")
            B = {"exp":1/k, "gauss":1/k**2, "thermal_k0":1/np.log(n)}[name]
            edge = n*(1+np.log(H))
            bulk = n*H**2*B*(1+np.log(k))
            yield dict(N=n,k=k,H=H,kernel=name,u=.3,midpoint=response,
                       boundary_scale=edge,turn_scale=bulk,ratio=response/(edge+bulk))


def main():
    with (OUTPUT/"optimal_full_screens.csv").open() as f:
        baseline = {(int(r["N"]),int(r["k"]),r["kernel"]): float(r["midpoint"])
                    for r in csv.DictReader(f)}
    comparisons = 0
    for n in sorted({key[0] for key in baseline}):
        for row in budgets(n, range(1, n//2+1)):
            ref = baseline[n,row["k"],row["kernel"]]
            np.testing.assert_allclose(row["midpoint"],ref,rtol=1e-9,atol=1e-8)
            comparisons += 1
    print("Matched midpoint values",comparisons,flush=True)
    rows = []
    for n in (64,128,256,512):
        for k in (1,2,4,8,16,32,64):
            if n/k < 8:
                break
            rows.extend(budgets(n,[k]))
            print(n,k,[round(r["midpoint"],4) for r in rows[-3:]],flush=True)
    with (OUTPUT/"midpoint_gap_check.csv").open("w", newline="") as f:
        w=csv.DictWriter(f, fieldnames=list(rows[0]))
        w.writeheader()
        w.writerows(rows)


if __name__ == "__main__":
    main()
