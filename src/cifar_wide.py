"""Fixed-checkpoint N=128 block and combined two-width residual deployment."""

import argparse

import numpy as np
import torch

from .cifar_evaluate import assignment, fused
from .cifar_optics import (
    CACHE,
    DRAWS,
    Mesh,
    Sensors,
    calibration_geometry,
    chip,
    deploy,
    name_of,
    variants,
)
from .cifar_resnet import OUT, Model, data

GRID = ((0.30, 0.01), (0.30, 0.02))
WIDE_ID = (0, "wide")


def build():
    model = Model()
    w = torch.stack([c.weight for c in (model.layer2[1].conv1, model.layer2[1].conv2)])
    np.save(OUT / "conv_0_wide.npy", w.numpy())
    m = Mesh(128)
    stack, sens = chip(128), Sensors(128, 256)
    print("wide geometry", sens.count, flush=True)
    geometry = calibration_geometry(m, stack, sens)
    print("wide basis ready", flush=True)
    deploy(m, stack, sens, geometry, *WIDE_ID, GRID, 0, DRAWS)


@torch.no_grad()
def evaluate(device):
    torch.set_num_threads(3)
    X, y = data()
    y = y.numpy()
    blocks = assignment(y)
    net = fused(Model()).to(device, memory_format=torch.channels_last)
    # layer2.1 must stay unfused for direct substitution of the optical convolutions.
    net.layer2[1] = Model().layer2[1].to(device, memory_format=torch.channels_last)
    for u, level in GRID:
        wide = name_of(*WIDE_ID, u, level)
        mid = name_of(17, "noise", u, level)
        w128 = np.load(CACHE / f"{wide}.npy", mmap_mode="c")
        w64 = np.load(CACHE / f"{mid}.npy", mmap_mode="c")
        labels = variants(u, level)
        for combined in [False, True]:
            if not combined:
                net.set_weights(torch.stack(Model().optical).to(device))
            selected = ("port", "interior") if combined else ("bare", "port", "interior", "full")
            tag = name_of(17, "combined", u, level) if combined else wide
            scores = np.empty((len(selected), len(y), 10), dtype=np.float32)
            for d, ix in enumerate(blocks):
                inputs = X[ix].contiguous(memory_format=torch.channels_last).to(device)
                for j, p in enumerate(selected):
                    k = labels.index(p)
                    if combined:
                        net.set_weights(torch.from_numpy(w64[d, k]).to(device))
                    a, b = torch.from_numpy(w128[d, k]).to(device)
                    net.layer2[1].conv1.weight.copy_(a)
                    net.layer2[1].conv2.weight.copy_(b)
                    scores[j, ix] = net(inputs).cpu().numpy()
            assert np.isfinite(scores).all()
            np.savez_compressed(OUT / f"scores_{tag}.npz", policies=selected, scores=scores)
            print(tag, (scores.argmax(2) == y).mean(1), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--evaluate", action="store_true")
    parser.add_argument("--device", default="mps")
    args = parser.parse_args()
    torch.set_num_threads(1)
    if args.evaluate:
        evaluate(args.device)
    else:
        build()
