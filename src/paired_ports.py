"""Matched common-phase drives for the manuscript, including both port screens.

Run python -m src.paired_ports --workers 5 after src.wave_diagnostics.
All original draws are checked at x=0.5,2,6 before any new data are published.
"""
import argparse
from concurrent.futures import ProcessPoolExecutor
import numpy as np
from scipy.special import k0
from .mzi import proj_frob_error_sq
from .scaled_experiments import SEED, OUTPUT, get_mesh, get_field, mean_se, apply_screen, write_csv
from .wave_diagnostics import write_archive

DRIVES = (.5, 1., 2., 4., 6.)
POLICIES = ("bare", "edge2", "mid2")
KERNELS = ("exp", "gauss", "thermal_k0")


def batch(job):
    n, kernel, start = job
    mesh = get_mesh(n)
    field = get_field(n, kernel, .3)
    D = k0(.5 / (.3*n)) if kernel == "thermal_k0" else 1.
    out = np.empty((25, len(DRIVES), len(POLICIES), 2))
    for j in range(len(out)):
        rng = np.random.default_rng([SEED,37,n,KERNELS.index(kernel),start+j])
        z = field.draw(rng)
        nominal = mesh.blocks(*mesh.angles(rng))
        ideal = mesh.transfer(nominal)
        E, profile = mesh.responses(z, np.zeros_like(z), False)
        E -= .5*(z @ z)
        controls = [mesh.calibrate(E,profile,p) for p in POLICIES]
        # For the two ports the centered cross Gram is zero.
        np.testing.assert_allclose(controls[1][0][0],-profile[0],atol=1e-9)
        np.testing.assert_allclose(controls[1][0][n],-profile[n],atol=1e-9)
        for i,x in enumerate(DRIVES):
            sigma = x*np.sqrt(D)/n
            blocks = nominal * np.exp(.5j*sigma*z)[:,None]
            bare = mesh.transfer(blocks)
            for l,(cmd,q,_) in enumerate(controls):
                U = apply_screen(mesh,blocks,bare,cmd,sigma)
                out[j,i,l] = proj_frob_error_sq(ideal,U)/n, sigma*sigma*q/n
                if l==1 and j==0 and start==0:
                    direct = mesh.transfer(blocks,{t:sigma*a for t,a in cmd.items()})
                    np.testing.assert_allclose(direct,U,rtol=0,atol=2e-13)
    return out


def check(data,old):
    assert data.shape==(1000,5,3,2) and np.isfinite(data).all()
    assert data.min()>-1.e-10 and data[...,0].max()<=2+1.e-10
    ref=old.reshape(1000,3,3,2)[:,:,:2,:]
    current=data[:,::2,::2,:]
    np.testing.assert_allclose(current,ref,atol=1.e-11,rtol=1.e-11)
    return np.max(abs(current-ref))


def run(workers):
    rows, archive = [], {}
    with np.load(OUTPUT/"diagnostic_draws.npz") as old, ProcessPoolExecutor(workers) as pool:
        for n in (64,128,256):
            for k in KERNELS:
                a = np.concatenate(list(pool.map(batch,[(n,k,i) for i in range(0,1000,25)])))
                error = check(a,old[f"collapse_{n}_{k}"])
                archive[f"paired_{n}_{k}"]=a
                print(n,k,"max discrepancy",error,flush=True)
                for i,x in enumerate(DRIVES):
                    gain,se_gain = mean_se(a[:,i,1,0]-a[:,i,2,0])
                    for l,pol in enumerate(POLICIES):
                        err,se=mean_se(a[:,i,l,0])
                        rows.append(dict(N=n,kernel=k,xi_over_N=.30,scaled_drive=x,policy=pol,
                                     trials=len(a),d2_over_N=err,se_d2_over_N=se,
                                     quad_over_N=a[:,i,l,1].mean(),port_minus_interior=gain,
                                     se_port_minus_interior=se_gain))
    write_archive("paired_common_draws.npz",archive)
    write_csv("paired_common.csv",rows)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workers",type=int,default=4)
    run(parser.parse_args().workers)
