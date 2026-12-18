"""Paired CIFAR-10 deployment. Each condition covers the full test set once.
32 disjoint stratified blocks see 32 thermal draws. All contrasts preserve pairing.
"""

import argparse
import time

import numpy as np
import torch
from torch import nn

from .cifar_optics import CACHE, DRAWS, LEVELS, name_of, variants
from .cifar_resnet import OUT, SEEDS, Model, data


def assignment(y):
    rng = np.random.default_rng(818529)
    # Shuffle within class, deal round robin and rotate the starting block.
    perm = np.hstack([rng.permutation(np.flatnonzero(y == c)) for c in range(10)])
    blocks = [perm[j::DRAWS] for j in range(DRAWS)]
    assert np.array_equal(np.sort(np.concatenate(blocks)), np.arange(10000))
    assert all(np.ptp(np.bincount(y[i])) <= 1 for i in blocks)
    return blocks


def fused(net):
    # Only the fixed suffix is fused. Optical convolutions are replaced at inference.
    from torch.nn.utils.fusion import fuse_conv_bn_eval

    for stage in [net.layer2, net.layer3, net.layer4]:
        for b in stage:
            b.conv1 = fuse_conv_bn_eval(b.conv1, b.bn1)
            b.conv2 = fuse_conv_bn_eval(b.conv2, b.bn2)
            b.bn1, b.bn2 = nn.Identity(), nn.Identity()
            if isinstance(b.downsample, nn.Sequential):
                b.downsample = fuse_conv_bn_eval(*b.downsample)
    return net


@torch.no_grad()
def run(device, resume):
    torch.set_num_threads(3)
    X, y = data()
    y = y.numpy()
    blocks = assignment(y)
    group = np.empty(len(y), dtype=np.int32)
    for d, ix in enumerate(blocks):
        group[ix] = d
    np.savez(OUT / "test_assignment.npz", draw=group, labels=y)
    start = time.monotonic()
    ref = Model()
    net = fused(Model()).to(device, memory_format=torch.channels_last)
    x = [X[ix].contiguous(memory_format=torch.channels_last).to(device) for ix in blocks]
    delta = (net(x[0][:16]).cpu() - ref(X[blocks[0][:16]])).abs().max()
    print("cpu/mps max logit difference", delta.item(), flush=True)
    assert delta < 0.001
    for u, level in LEVELS:
        for seed in SEEDS:
            for tr in ("clean", "noise"):
                tag = name_of(seed, tr, u, level)
                basename = f"{seed}_{tr}"
                dark = OUT / f"nominal_{basename}.npy"
                if not dark.exists() or (not resume and (u, level) == LEVELS[0]):
                    net.set_weights(torch.from_numpy(np.load(OUT / f"conv_{basename}.npy")).to(device))
                    nominal = np.empty((len(y), 10), dtype=np.float32)
                    for ix, inputs in zip(blocks, x):
                        nominal[ix] = net(inputs).cpu().numpy()
                    np.save(dark, nominal)
                    print(
                        basename,
                        "zero drift",
                        np.mean(nominal.argmax(1) == y),
                        round(time.monotonic() - start, 2),
                        flush=True,
                    )
                path = OUT / f"scores_{tag}.npz"
                if path.exists() and resume:
                    continue
                ws = np.load(CACHE / f"{tag}.npy", mmap_mode="c")
                labels = variants(u, level)
                scores = np.empty((len(labels), len(y), 10), dtype=np.float32)
                assert ws.shape[:2] == (DRAWS, len(labels))
                for draw, (ix, inputs) in enumerate(zip(blocks, x)):
                    for i, policy in enumerate(labels):
                        net.set_weights(torch.from_numpy(ws[draw, i]).to(device))
                        scores[i, ix] = net(inputs).cpu().numpy()
                assert np.isfinite(scores).all()
                np.savez_compressed(path, policies=labels, scores=scores)
                print(tag, (scores.argmax(2) == y).mean(1), round(time.monotonic() - start, 2), flush=True)


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--device", default="mps")
    ap.add_argument("--resume", action="store_true")
    a = ap.parse_args()
    run(a.device, a.resume)
