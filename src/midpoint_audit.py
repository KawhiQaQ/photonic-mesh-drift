"""Independent common-mode quadratic check, one fixed midpoint screen.

Conditional on the rail at the screen, two independent histories have
E|Y-Y'|² = 2 Var(Y | rail). Both use the same random Fourier frequency.
No MZI matrix, precomputed Gram or fitted command is used in the sampler.
The closed-form table is read only after the independent draws are complete.
"""
import csv
from pathlib import Path

import numpy as np
from scipy.stats import geninvgauss


OUT = Path(__file__).resolve().parents[1] / "results"
NAMES = ("exp", "gauss", "thermal_k0")
SEED = 20261216
TRIALS = 16384


def independent_sample(n, count, seed):
    if n % 2 or n < 4:
        raise ValueError("Expected an even width >= 4")
    rng = np.random.default_rng(np.random.SeedSequence([seed, n]))
    xi = 0.3*n
    # Normal divided by |N(0,1)| gives an isotropic Cauchy frequency.
    # For K0, y=s²/q has density proportional to exp[-q(y+1/y)]/y.
    q = 0.5/(2*xi)
    s2 = q*geninvgauss.rvs(0, 2*q, size=count, random_state=rng)
    sd = np.stack([1/np.abs(rng.standard_normal(count)), np.ones(count),
                   1/np.sqrt(2*s2)])/xi
    wt, wp = rng.standard_normal((2, 3, count))*sd
    start = rng.integers(0, n, size=count)
    re = np.zeros((3, count))
    im = np.zeros_like(re)
    # Each column matrix is symmetric. The backward process uses the same
    # local transition rule. The two sides are independent given the rail.
    for order in (range(n//2-1, -1, -1), range(n//2, n)):
        rail = np.broadcast_to(start, (2, count)).copy()
        for c in order:
            p = rail - (1 - ((rail+c) & 1))
            active = (p >= 0) & (p+1 < n)
            # Slot p+1/2 can be replaced by p because a common phase drops out.
            for j, sign in enumerate((1, -1)):
                phase = wt*c + wp*p[j]
                weight = sign*active[j]
                re += weight*np.cos(phase)
                im += weight*np.sin(phase)
            k = np.minimum(2*np.minimum(p+1, n-1-p), 2*min(c, n-1-c)+1)
            cross = rng.random(rail.shape) < k/(1+k)
            rail += cross*(2*(p-rail)+1)
    # Mass n, factor 1/2 for the conditional pair, and (1/2)^2 per gate.
    return (n/8)*(re**2 + im**2)


def main():
    observations = {}
    for n in (64, 256, 512, 4096, 8192):
        values = observations[n, SEED] = independent_sample(n, TRIALS, SEED)
        if not np.all(np.isfinite(values)):
            raise ArithmeticError("Nonfinite Fourier sample")
        print(n, values.mean(1)/n**3, flush=True)
    # Additional run at the width flagged by the first comparison.
    # Retain all nine original comparisons, including the two over 2 SE.
    observations[64, SEED+1] = independent_sample(64, 65536, SEED+1)
    with (OUT/"midpoint_gap_check.csv").open() as f:
        refs = {(int(r["N"]), r["kernel"]): float(r["midpoint"])
                for r in csv.DictReader(f) if int(r["k"]) == 1}
    rows = []
    for (n, seed), samples in observations.items():
        for name, v in zip(NAMES, samples):
            mean, se = v.mean(), v.std(ddof=1)/np.sqrt(v.size)
            norm = (np.log(n) if name == "thermal_k0" else 1)/n**3
            ref = refs.get((n, name))
            if n <= 512 and ref is None:
                raise RuntimeError("Missing small-width reference")
            rows.append(dict(N=n, k=1, cut=n//2, u=0.3, kernel=name, seed=seed,
                             samples=v.size, mean=mean, se=se, scaled=mean*norm,
                             scaled_se=se*norm, reference=ref,
                             z=(mean-ref)/se if ref is not None else None))
    with (OUT/"midpoint_audit.csv").open("w", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)
    np.savez_compressed(OUT/"midpoint_audit.npz",
                        **{f"N{n}_seed{seed}": v for (n, seed), v in observations.items()})


if __name__ == "__main__":
    main()
