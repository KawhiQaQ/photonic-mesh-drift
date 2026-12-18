"""CIFAR-10 ResNet-18. Fit only the four layer1 convolutions from a fixed checkpoint."""

import argparse
import csv
import hashlib
import os
import subprocess
import tarfile
import time
from pathlib import Path

import numpy as np
import torch
import torch.nn.functional as F
from torch import nn

DATA = Path(os.environ.get("PHOTONIC_DATA", Path.home() / ".cache" / "photonic-mesh-drift"))
OUT = Path(__file__).resolve().parents[1] / "results" / "cifar_resnet"
OUT.mkdir(parents=True, exist_ok=True)
SEEDS = (17, 31, 67)
ARCHIVE = "cifar-10-binary.tar.gz"
WEIGHTS = "resnet18_cifar10.bin"
SOURCES = {
    ARCHIVE: (
        "https://www.cs.toronto.edu/~kriz/cifar-10-binary.tar.gz",
        "c4a38c50a1bc5f3a1c5537f2155ab9d68f9f25eb1ed8d9ddda3db29a59bca1dd",
    ),
    WEIGHTS: (
        (
            "https://huggingface.co/edadaltocg/resnet18_cifar10/resolve/"
            "ccacbae365101b9bfa45e1f17f4acac30c2601b2/pytorch_model.bin"
        ),
        "f656242526b567dbd46857276acbcfcb4ee74a7f8a7ae5e56557b7e8fa5d914a",
    ),
}


def source(name):
    url, expected = SOURCES[name]
    path = DATA / name
    DATA.mkdir(parents=True, exist_ok=True)
    if not path.is_file():
        partial = DATA / (name + ".part")
        subprocess.run(["curl", "-fLsS", "--retry", "3", url, "-o", str(partial)], check=True)
        if hashlib.sha256(partial.read_bytes()).hexdigest() != expected:
            raise ValueError("Unexpected download")
        partial.replace(path)
    if hashlib.sha256(path.read_bytes()).hexdigest() != expected:
        raise ValueError(f"Unexpected digest for {name}")
    return path


def data(train=False):
    names = [f"data_batch_{k}" for k in range(1, 6)] if train else ["test_batch"]
    with tarfile.open(source(ARCHIVE), "r:gz") as f:
        a = np.vstack(
            [
                np.frombuffer(f.extractfile(f"cifar-10-batches-bin/{s}.bin").read(), dtype=np.uint8).reshape(
                    10000, 3073
                )
                for s in names
            ]
        )
    x = torch.tensor(a[:, 1:]).view(-1, 3, 32, 32).float().div_(255)
    x.sub_(torch.tensor([0.4914, 0.4822, 0.4465])[None, :, None, None])
    x.div_(torch.tensor([0.2023, 0.1994, 0.2010])[None, :, None, None])
    y = torch.tensor(a[:, 0], dtype=torch.long)
    assert (torch.bincount(y) == len(y) // 10).all()
    return x.contiguous(memory_format=torch.channels_last), y


def conv(ci, co, stride=1, k=3):
    return nn.Conv2d(ci, co, k, stride, k // 2, bias=False)


class Block(nn.Module):
    def __init__(self, ci, co, stride=1):
        super().__init__()
        self.conv1 = conv(ci, co, stride)
        self.bn1 = nn.BatchNorm2d(co)
        self.conv2 = conv(co, co)
        self.bn2 = nn.BatchNorm2d(co)
        self.downsample = (
            nn.Sequential(conv(ci, co, stride, 1), nn.BatchNorm2d(co)) if ci != co else nn.Identity()
        )

    def forward(self, x):
        h = F.relu(self.bn1(self.conv1(x)))
        return F.relu(self.bn2(self.conv2(h)) + self.downsample(x))


class Model(nn.Module):
    def __init__(self):
        super().__init__()
        self.conv1, self.bn1 = conv(3, 64), nn.BatchNorm2d(64)
        self.layer1 = nn.Sequential(Block(64, 64), Block(64, 64))
        for i, c in enumerate([128, 256, 512], 2):
            setattr(self, f"layer{i}", nn.Sequential(Block(c // 2, c, 2), Block(c, c)))
        self.fc = nn.Linear(512, 10)
        self.load_state_dict(torch.load(source(WEIGHTS), weights_only=True, map_location="cpu"), strict=True)
        self.eval().requires_grad_(False)

    @property
    def optical(self):
        return [c.weight for b in self.layer1 for c in (b.conv1, b.conv2)]

    def set_weights(self, w):
        assert tuple(w.shape) == (4, 64, 64, 3, 3)
        with torch.no_grad():
            for a, b in zip(self.optical, w):
                a.copy_(b)

    def forward(self, x):
        x = self.layer1(F.relu(self.bn1(self.conv1(x))))
        x = self.layer4(self.layer3(self.layer2(x)))
        return self.fc(x.mean((2, 3)))


def evaluate(net, x, y, device, batch=256):
    start = time.monotonic()
    with torch.no_grad():
        scores = torch.cat([net(z.to(device)) for z in x.split(batch)]).cpu().double()
    return {
        "correct": int((scores.argmax(1) == y).sum()),
        "n": len(y),
        "nll": F.cross_entropy(scores, y).item(),
        "seconds": time.monotonic() - start,
    }


def fit(seed, noise, steps, x, y, device):
    # Both arms of each pair receive exactly the same images, ordering and augmentations.
    name = f"{seed}_{'noise' if noise else 'clean'}"
    net = Model().to(device)
    for w in net.optical:
        w.requires_grad_(True)
    opt = torch.optim.SGD(net.optical, lr=0.001, momentum=0.9)
    rng = np.random.default_rng(seed)
    eps = torch.Generator().manual_seed(1000 + seed)
    indices = rng.permutation(len(y))
    assert 128 * steps <= len(indices)
    start = time.monotonic()
    with open(OUT / f"fit_{name}.csv", "w", newline="") as f:
        log = csv.writer(f)
        log.writerow(["step", "batch_loss", "correct", "elapsed_s"])
        for j in range(steps):
            idx = indices[128 * j : 128 * (j + 1)]
            batch = x[idx]
            flip = rng.random(len(idx)) < 0.5
            batch[flip] = batch[flip].flip(-1)
            # Reflect padding and an independent random translation per example.
            batch = F.pad(batch, (4, 4, 4, 4), mode="reflect")
            batch = torch.stack(
                [im[:, r : r + 32, c : c + 32] for im, (r, c) in zip(batch, rng.integers(0, 9, (len(idx), 2)))]
            )
            opt.zero_grad(set_to_none=True)
            if noise:
                original = torch.stack(net.optical).detach()
                perturb = torch.randn(original.shape, generator=eps).to(device)
                net.set_weights(
                    original + 0.06 * original.square().mean((1, 2, 3, 4), keepdim=True).sqrt() * perturb
                )
            logits = net(batch.contiguous().to(device))
            target = y[idx].to(device)
            loss = F.cross_entropy(logits, target)
            loss.backward()
            if noise:
                net.set_weights(original)
            opt.step()
            record = [j + 1, loss.item(), int((logits.argmax(1) == target).sum()), time.monotonic() - start]
            log.writerow(record)
            if j % 32 == 0 or j == steps - 1:
                print(name, *record, flush=True)
                f.flush()
    w = torch.stack(net.optical).detach().cpu().numpy()
    assert np.isfinite(w).all()
    np.save(OUT / f"conv_{name}.npy", w)


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--fit", action="store_true")
    ap.add_argument("--device", default="mps")
    ap.add_argument("--steps", type=int, default=128)
    args = ap.parse_args()
    torch.set_num_threads(3)
    X, Y = data(args.fit)
    if args.fit:
        for seed in SEEDS:
            for noise in [False, True]:
                fit(seed, noise, args.steps, X, Y, args.device)
    else:
        model = Model().to(args.device, memory_format=torch.channels_last)
        print(evaluate(model, X, Y, args.device), flush=True)
