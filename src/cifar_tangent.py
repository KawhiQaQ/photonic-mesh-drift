"""Separate the ensemble approximation from finite drive on trained optical programs."""

import ctypes
import subprocess
import tempfile
from pathlib import Path

import numpy as np
import pandas as pd

from .cifar_optics import (
    DRAWS,
    LEVELS,
    Mesh,
    N,
    Sensors,
    calibration_geometry,
    chip,
    compile_weights,
    frozen,
    name_of,
    program,
    temperature,
)
from .cifar_resnet import OUT, SEEDS
from .soi_heat import bypass_phases, heat_blocks, rails_at_gates


def backend():
    with tempfile.TemporaryDirectory() as tmp:
        obj = Path(tmp) / "tangent.so"
        subprocess.run(
            [
                "c++",
                "-std=c++17",
                "-O3",
                "-shared",
                "-fPIC",
                str(Path(__file__).with_name("resnet_tangent.cpp")),
                "-o",
                str(obj),
            ],
            check=True,
        )
        fn = ctypes.CDLL(str(obj)).tangent

        def arr(t):
            return np.ctypeslib.ndpointer(t, flags="C_CONTIGUOUS")

        fn.argtypes = [
            ctypes.c_int,
            ctypes.c_int,
            arr(np.int32),
            arr(complex),
            arr(complex),
            arr(float),
            arr(complex),
        ]
        fn.restype = None
    return fn


def phases(m, key, cmd):
    left = np.zeros((len(m.gates), 2))
    remaining = np.zeros(N)
    cuts = dict(zip(m.cuts[key], cmd))
    for c, (sl, p, _) in enumerate(m.columns):
        if c in cuts:
            remaining += cuts[c]
        left[sl, 0], left[sl, 1] = remaining[p], remaining[p + 1]
        remaining[p] = remaining[p + 1] = 0.0
    if N in cuts:
        remaining += cuts[N]
    return left, remaining


def response(fn, m, tt, pp, nominal, alpha, angles, idle, key, verify):
    # A local derivative is i*(internal and external contributions).
    tu, tl, eu, el = angles
    a = m.blocks(tt, pp)
    delta = 0.5j * np.exp(1j * tt) * (tu - tl)
    ext = np.exp(1j * pp)
    b = np.column_stack((delta * ext, 1j * delta, 1j * delta * ext, -delta))
    b[:, ::2] += 1j * (tl + eu)[:, None] * a[:, ::2]
    b[:, 1::2] += 1j * (tl + el)[:, None] * a[:, 1::2]
    # Bypass and screen derivatives both act at column cuts.
    left, tail = phases(m, key, alpha)
    first = m.col.searchsorted(np.arange(1, N, 2))
    left[first, 0] += idle[:, 0]
    left[first + N // 2 - 1, 1] += idle[:, 1]
    b[:, :2] += 1j * left[:, 0, None] * a[:, :2]
    b[:, 2:] += 1j * left[:, 1, None] * a[:, 2:]
    deriv = np.zeros((N, N), complex)
    fn(N, len(tt), m.port, a, b, tail, deriv)
    deriv = deriv.T
    gap = 0.0
    if verify:

        def shifted(h):
            blocks = heat_blocks(m, tt, pp, [h * x for x in angles], h * idle)
            return m.transfer(blocks, dict(zip(m.cuts[key], h * alpha)))

        h = 1.0e-5
        slope = (shifted(h) - shifted(-h)) / (2 * h)
        gap = float(np.max(abs(deriv - slope)))
        assert gap < 1.0e-6, gap
    centered = deriv - nominal * (np.vdot(nominal, deriv) / N)
    return np.vdot(centered, centered).real / N, gap


def main():
    fn = backend()
    m, stack, sens = Mesh(N), chip(N), Sensors(N, 2 * N)
    geom = calibration_geometry(m, stack, sens)
    rows = []
    # The paired contrast has no receiver term because the optical metric is projective.
    for seed in SEEDS:
        for tr in ("clean", "noise"):
            w = np.load(OUT / f"conv_{seed}_{tr}.npy")
            t, p, d, _s, _err, nom = compile_weights(m, w)
            power = program(m, t, p, True)
            gain, stamp = frozen(geom, power)
            U = np.conj(d) * nom
            for u, level in LEVELS:
                tag = name_of(seed, tr, u, level)
                observed = pd.read_csv(OUT / f"optics_{tag}.csv").set_index(["draw", "policy"])
                assert (observed.filter_sha256 == stamp).all()
                for draw in range(DRAWS):
                    avg, read, noise = temperature(stack, sens, u, power, draw)
                    cmd = gain(level * read + noise)
                    rails = rails_at_gates(m, avg * level)
                    idle = bypass_phases(m, avg * level)
                    row = {"seed": seed, "training": tr, "u": u, "level": level, "draw": draw}
                    for pol, key in (("port", "edge2"), ("interior", "mid2")):
                        results = [
                            response(
                                fn,
                                m,
                                t[i],
                                p[i],
                                U[i],
                                cmd[key][i],
                                [z[i] for z in rails],
                                idle[i],
                                key,
                                draw == 0 and i < 2,
                            )
                            for i in range(len(t))
                        ]
                        row[pol] = np.mean([r[0] for r in results])
                        row[pol + "_slope_error"] = max(r[1] for r in results) if draw == 0 else None
                    row["fixed_gain"] = row["port"] - row["interior"]
                    port = observed.loc[draw, "port"]
                    interior = observed.loc[draw, "interior"]
                    row["ensemble_gain"] = interior.predicted_gain - port.predicted_gain
                    row["finite_gain"] = port.d2_per_mode - interior.d2_per_mode
                    rows.append(row)
                print(
                    tag,
                    np.mean(
                        [[r[k] for k in ["ensemble_gain", "fixed_gain", "finite_gain"]] for r in rows[-DRAWS:]],
                        axis=0,
                    ),
                    flush=True,
                )
    df = pd.DataFrame(rows)
    df.to_csv(OUT / "directional.csv", index=False)
    df.groupby(["training", "u", "level"], as_index=False)[
        ["ensemble_gain", "fixed_gain", "finite_gain"]
    ].mean().to_csv(OUT / "directional_means.csv", index=False)


if __name__ == "__main__":
    main()
