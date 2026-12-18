"""Post hoc, paired short-range diagnostic on one fixed CIFAR checkpoint."""

import argparse

import numpy as np
import pandas as pd
import torch

from .blind_transfer import matrices
from .cifar_evaluate import assignment, fused
from .cifar_optics import (
    CACHE,
    Mesh,
    Sensors,
    batch_commands,
    chip,
    compile_weights,
    program,
    temperature,
    variants,
)
from .cifar_resnet import OUT, Model, data
from .cifar_summary import blocks, estimate
from .soi_heat import PHASE_PER_K, bypass_phases, heat_blocks, rails_at_gates
from .soi_inference import SensorFilter


@torch.no_grad()
def run(device="mps"):
    torch.set_num_threads(2)
    net = fused(Model()).to(device, memory_format=torch.channels_last)
    X, y = data()
    y = y.numpy()
    m, stack, sens = Mesh(64), chip(64), Sensors(64, 128)
    t, p, d, s, _, nominal = compile_weights(m, np.load(OUT / "conv_17_noise.npy"))
    power = program(m, t, p, True)
    estimator = SensorFilter(m, stack, sens, power, True, phase_reference=True)
    blind = estimator.freeze(0.02, 0.30)
    matched = estimator.freeze(0.02, 0.08)
    del estimator
    tag = "17_noise_u8_d20"
    cached = np.load(CACHE / (tag + ".npy"), mmap_mode="r")
    original = np.load(OUT / f"scores_{tag}.npz")
    names = ("blind", "blind_trueLO", "full_blindLO", "matched", "full")
    scores = np.empty((5, 10000, 10), dtype=np.float32)
    for i, key in [(0, "interior"), (4, "full")]:
        scores[i] = original["scores"][list(original["policies"]).index(key)]
    for draw, ix in enumerate(assignment(y)):
        avg, therm, noise = temperature(stack, sens, 0.08, power, draw)
        avg *= 0.02
        a, b = [method(0.02 * therm + noise) for method in [blind, matched]]
        full = batch_commands(m, avg, True)
        osc = a["reference"].reshape(-1, 2).sum(1)
        true = PHASE_PER_K / 64 * avg.sum((1, 2)).reshape(-1, 2).sum(1)
        osc_match = b["reference"].reshape(-1, 2).sum(1)
        optical = [
            heat_blocks(m, tt, pp, rr, idle)
            for tt, pp, idle, *rr in zip(t, p, bypass_phases(m, avg), *rails_at_gates(m, avg))
        ]
        x = X[ix].contiguous(memory_format=torch.channels_last).to(device)
        for i, (cmd, phase) in enumerate([(a, true), (full, osc), (b, osc_match)], 1):
            w, _ = matrices(m, optical, d, s, nominal, "mid2", cmd["mid2"])

            def tensor(lo, w=w):
                return (
                    (w * np.exp(-1j * lo[:, None, None])).real.reshape(4, 3, 3, 64, 64).transpose(0, 3, 4, 1, 2)
                )

            if i <= 2:
                k = variants(0.08, 0.02).index("interior" if i == 1 else "full")
                np.testing.assert_allclose(
                    tensor(osc if i == 1 else true), cached[draw, k], atol=4e-8, rtol=1e-6
                )
            net.set_weights(torch.tensor(tensor(phase), dtype=torch.float32, device=device))
            scores[i, ix] = net(x).cpu().numpy()
    assert np.isfinite(scores).all()
    np.savez_compressed(OUT / "short_diagnostic.npz", scores=scores, policies=names)
    group = np.load(OUT / "test_assignment.npz")["draw"]
    rows = []
    for i, name in enumerate(names):
        v = blocks(scores[i], y, group)
        n = v["count"].to_numpy()
        acc = 100 * v.correct.to_numpy() / n
        if i == 0:
            base = acc
        diff, lo, hi = estimate(acc - base, n)
        rows.append(
            {
                "control": name,
                "accuracy": np.average(acc, weights=n),
                "nll": v.nll_sum.sum() / len(y),
                "delta_pp": diff,
                "lo": lo,
                "hi": hi,
            }
        )
    frame = pd.DataFrame(rows)
    print(frame.to_string(index=False))
    frame.to_csv(OUT / "short_diagnostic.csv", index=False)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--device", default="cpu")
    run(parser.parse_args().device)
