"""Paired full-transfer test of cuts chosen by the quadratic objective.

Common-mode phases only. No per-draw location search. Run from the project
root after src.screen_optimum. Results contain one row per setting and a
paired archive ordered as [midpoint finite, optimum finite, midpoint
quadratic, optimum quadratic]. Each setting uses the same drift for all
policies, budgets and drive levels. The final column checks direct finite
phase cancellation by the staggered exact-cover construction.
"""
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
import csv
import numpy as np
from scipy.special import k0
from .wave_mesh import Mesh, DriftField
from .mzi import proj_frob_error_sq

OUT = Path(__file__).resolve().parents[1]/"results"
KERNELS = ("exp", "gauss", "thermal_k0")
WIDTHS = (32, 48)
BUDGETS = (2, 8)
DRIVES = (2., 6.)
TRIALS = 4096
STEP = 128


def layout(n, kernel):
    with (OUT/"optimal_full_screens.csv").open() as f:
        return {int(r["k"]): r for r in csv.DictReader(f)
                if int(r["N"]) == n and r["kernel"] == kernel and float(r["u"]) == .30}


def exact_cover(mesh, z):
    cmd = {}
    for c, (sl, p, _) in enumerate(mesh.columns):
        a = cmd.setdefault(c+(c%2 == 0), np.zeros(mesh.n))
        a[p] -= z[sl]/2
        a[p+1] -= z[sl]/2
    return cmd


def batch(job):
    n, kernel, start, *options = job
    budgets = BUDGETS if not options else (2,)
    m = Mesh(n)
    settings = layout(n,kernel)
    f = DriftField(m,kernel,.3)
    D = k0(.5/(.3*n)) if kernel == "thermal_k0" else 1.
    sigma = np.sqrt(D)*np.array(DRIVES)/n
    for k in budgets:
        m.cuts[f"mid{k}"] = tuple(round((i+.5)*n/k) for i in range(k))
        m.cuts[f"dp{k}"] = tuple(map(int,settings[k]["optimal_cuts"].split()))
    zero = np.zeros(len(m.port))
    out = np.empty((STEP,len(budgets),len(DRIVES),4))
    cover = np.empty(STEP)
    for i in range(STEP):
        rng = np.random.default_rng([110799,n,KERNELS.index(kernel),start+i])
        z = f.draw(rng)
        blocks = m.blocks(*m.angles(rng))
        ideal = m.transfer(blocks)
        phase = blocks * np.exp(.5j*z)[:,None]
        corrected = m.transfer(phase,exact_cover(m,z))
        cover[i] = np.linalg.norm(corrected-ideal)/np.sqrt(n)
        E, profile = m.responses(z,zero,False)
        E -= .5*(z@z)
        for j,k in enumerate(budgets):
            for t,policy in enumerate((f"mid{k}",f"dp{k}")):
                cmd,q,_ = m.calibrate(E,profile,policy)
                for l,sig in enumerate(sigma):
                    shifted = blocks*np.exp(.5j*z*sig)[:,None]
                    U = m.transfer(shifted,{a:sig*v for a,v in cmd.items()})
                    out[i,j,l,t] = proj_frob_error_sq(ideal,U)/n
                    out[i,j,l,t+2] = sig*sig*q/n
    if not np.isfinite(out).all() or not np.isfinite(cover).all() or cover.max() > 1e-10:
        raise ArithmeticError("Invalid optical response or failed exact cover")
    return out,cover


def main():
    rows,archive = [],{}
    with ProcessPoolExecutor(3) as pool:
        for n in WIDTHS:
            for kernel in KERNELS:
                jobs = [(n,kernel,i) for i in range(0,TRIALS,STEP)]
                data,cover = map(np.concatenate, zip(*pool.map(batch,jobs)))
                archive[f"cover_{n}_{kernel}"] = cover
                settings = layout(n,kernel)
                D = k0(.5/(.3*n)) if kernel=="thermal_k0" else 1.
                for j,k in enumerate(BUDGETS):
                    r = settings[k]
                    for l,x in enumerate(DRIVES):
                        key = f"paired_{n}_{kernel}_k{k}_x{int(x)}"
                        archive[key] = data[:,j,l]
                        mid,opt,qmid,qopt = data[:,j,l].T
                        paired,quad = mid-opt,qmid-qopt
                        theory = (float(r["midpoint"])-float(r["minimum"]))*D*x*x/n**3
                        se = lambda a: a.std(ddof=1)/np.sqrt(len(a))
                        if abs(quad.mean()-theory) > 6*se(quad)+1e-10:
                            raise ArithmeticError(f"Quadratic disagreement for {key}")
                        rows.append(dict(N=n,kernel=kernel,k=k,x=x,u=.3,sigma=x*np.sqrt(D)/n,
                            trials=TRIALS,cuts_dp=r["optimal_cuts"],mid=mid.mean(),dp=opt.mean(),
                            benefit=paired.mean(),se=se(paired),theory=theory,
                            mc_quadratic=quad.mean(),mc_quadratic_se=se(quad),
                            max_exact_cover=cover.max(),key=key))
                print("verified",n,kernel, "cover",cover.max(),flush=True)
    np.savez_compressed(OUT/"placement_control.npz",**archive)
    with (OUT/"placement_control.csv").open("w",newline="") as f:
        writer=csv.DictWriter(f,fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)


def replicate():
    """Fixed, disjoint follow-up of the two ambiguous two-screen comparisons.

    Control variate with coefficient one, calibrated by the exact Markov
    quadratic expectation. The original exploratory cells stay untouched.
    """
    count = 65536
    rows, archive = [], {}
    with ProcessPoolExecutor(3) as pool:
        for n,kernel in ((32,"exp"), (48,"thermal_k0")):
            jobs = [(n,kernel,i,2) for i in range(TRIALS,TRIALS+count,STEP)]
            data,cover = map(np.concatenate,zip(*pool.map(batch,jobs)))
            archive[f"cover_{n}_{kernel}"] = cover
            r = layout(n,kernel)[2]
            D = k0(.5/(.3*n)) if kernel == "thermal_k0" else 1.
            for l,x in enumerate(DRIVES):
                key = f"paired_{n}_{kernel}_k2_x{int(x)}"
                archive[key] = data[:,0,l]
                a,b,c,d = data[:,0,l].T
                delta = a-b
                theory = (float(r["midpoint"])-float(r["minimum"]))*D*x*x/n**3
                cv = delta-(c-d)+theory
                se = lambda t: t.std(ddof=1)/np.sqrt(count)
                rows.append(dict(N=n,kernel=kernel,k=2,x=x,trials=count,seed_start=TRIALS,
                                 mid=a.mean(),dp=b.mean(),benefit=delta.mean(),se=se(delta),
                                 theory=theory,mc_quadratic=(c-d).mean(),mc_quadratic_se=se(c-d),
                                 adjusted=cv.mean(),adjusted_se=se(cv),max_exact_cover=cover.max(),
                                 key=key))
                print(key, "adjusted relative benefit", cv.mean()/a.mean(),
                      "adjusted relative SE", se(cv)/a.mean(),flush=True)
    np.savez_compressed(OUT/"placement_followup.npz", **archive)
    with (OUT/"placement_followup.csv").open("w",newline="") as f:
        writer=csv.DictWriter(f,fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser()
    parser.add_argument("--replicate",action="store_true")
    if parser.parse_args().replicate:
        replicate()
    else:
        main()
