"""Direct covariance contraction for fixed trained programs, independent of accuracy."""

import csv
import ctypes
import subprocess
import tempfile
import time
from pathlib import Path

import numpy as np
import torch
from scipy.special import k0

from .cifar_optics import compile_weights
from .cifar_resnet import OUT, SEEDS, Model
from .mzi import eval_mesh_unitary
from .soi_inference import compiled
from .wave_mesh import Mesh


def lag_kernel():
    with tempfile.TemporaryDirectory() as tmp:
        lib = Path(tmp) / "program_lags.so"
        subprocess.run(
            [
                "c++",
                "-std=c++17",
                "-O3",
                "-shared",
                "-fPIC",
                str(Path(__file__).with_name("resnet_lags.cpp")),
                "-o",
                str(lib),
            ],
            check=True,
        )
        fn = ctypes.CDLL(str(lib)).program_lags

        def array(t):
            return np.ctypeslib.ndpointer(t, flags="C_CONTIGUOUS")

        fn.argtypes = [ctypes.c_int, array(np.int32), array(np.int32), array(complex), array(float)]
        fn.restype = None
    return fn


def lags(fn, m, t, p):
    L = np.zeros((m.n, m.n))
    starts = np.searchsorted(m.col, np.arange(m.n + 1)).astype(np.int32)
    fn(m.n, starts, m.port, m.blocks(t, p), L)
    np.testing.assert_allclose(L[0, 0], len(t) * (0.5 - 1 / m.n), rtol=1e-10)
    return L


def audit(fn):
    # Independent single-phase difference of the optical matrix (exact at pi shift).
    m = Mesh(8)
    t, p = m.angles(np.random.default_rng(7862))
    U = eval_mesh_unitary(8, m.gates, t, p)
    tangent = np.array(
        [
            (U - eval_mesh_unitary(8, m.gates, t, p, common_modes=row)) / 4 - U / 8
            for row in np.pi * np.eye(len(p))
        ]
    )
    K = np.einsum("aij,bij->ab", tangent, tangent.conj()).real
    L = np.zeros((8, 8))
    np.add.at(L, (abs(m.col[:, None] - m.col), abs(m.port[:, None] - m.port)), K)
    direct = lags(fn, m, t, p)
    np.testing.assert_allclose(L, direct, atol=1e-11, rtol=0)
    print("direct lag error", np.max(abs(L - direct)), flush=True)


def rows(name, fn, m, t, p, err):
    n = m.n
    z = np.arange(n)
    r = np.hypot(z[:, None], z)
    ks = []
    for u in (0.08, 0.30, 0.70):
        xi = n * u
        for label, C in (
            ("gauss", np.exp(-0.5 * (r / xi) ** 2)),
            ("exp", np.exp(-r / xi)),
            ("thermal_k0", k0(np.hypot(r, 0.5) / xi) / k0(0.5 / xi)),
        ):
            ks.append((u, label, C))
    for i, (ti, pi) in enumerate(zip(t, p)):
        L = lags(fn, m, ti, pi)
        for u, label, C in ks:
            R = float((C * L).sum())
            assert R > 0
            scaled = R / n**3 * (np.log(n) if label == "thermal_k0" else 1.0)
            yield {
                "program": name,
                "n": n,
                "tile": i // 2,
                "factor": "Vh" if i % 2 else "U",
                "u": u,
                "kernel": label,
                "response": R,
                "scaled": scaled,
                "compile_error": err,
            }


def main():
    torch.set_num_threads(1)
    fn = lag_kernel()
    audit(fn)
    tic = time.monotonic()
    out = []
    # Same learned kernel, nested leading channel blocks. These are operator controls only.
    base = Model().layer3[1].conv2.weight.detach().numpy()
    for n in (16, 32, 64, 128, 256):
        m = Mesh(n)
        w = base[:n, :n, 1, 1][None]
        t, p, _, _, err = compiled(m, w)
        out.extend(rows("nested_layer3.1.conv2_center", fn, m, t, p, err))
        print(
            n,
            "scaled U, Vh",
            [round(r["scaled"], 6) for r in out[-18:] if r["u"] == 0.3],
            "error",
            err,
            round(time.monotonic() - tic, 2),
            flush=True,
        )
    m = Mesh(64)
    for seed in SEEDS:
        for tr in ("clean", "noise"):
            name = f"{seed}_{tr}"
            w = np.load(OUT / f"conv_{name}.npy")
            t, p, _d, _s, err, _nom = compile_weights(m, w)
            out.extend(rows(name, fn, m, t, p, err))
            print(name, len(out), time.monotonic() - tic, flush=True)
    with (OUT / "program_scaling.csv").open("w", newline="") as file:
        w = csv.DictWriter(file, fieldnames=list(out[0]))
        w.writeheader()
        w.writerows(out)


if __name__ == "__main__":
    main()
