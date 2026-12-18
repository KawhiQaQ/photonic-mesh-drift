"""Train the clean and weight-noise controls on the official Optdigits writer split."""

from pathlib import Path
import csv
import numpy as np
import torch
from torch import nn
from sklearn.model_selection import train_test_split

OUT = Path(__file__).resolve().parents[1] / "results" / "soi_task"
WIDTH = 16
DEPTH = 16
SEEDS = (17, 31, 67)


def data():
    inputs = OUT / "optdigits.npz"
    if not inputs.exists():
        OUT.mkdir(exist_ok=True, parents=True)
        folder = Path(__file__).resolve().parents[1] / "data"
        train = np.loadtxt(folder / "optdigits.tra", delimiter=",")
        test = np.loadtxt(folder / "optdigits.tes", delimiter=",")
        if train.shape != (3823, 65) or test.shape != (1797, 65):
            raise ValueError("Expected the original UCI Optdigits writer split")
        np.savez_compressed(inputs, train=train, test=test)
    with np.load(inputs) as a:
        training, test = a["train"], a["test"]
    tr, va = train_test_split(
        np.arange(len(training)), test_size=0.15, random_state=1231, stratify=training[:, -1]
    )
    x = training[:, :-1].astype(float) / 16
    mean = x[tr].mean(0)
    _, _, v = np.linalg.svd(x[tr] - mean, full_matrices=False)
    proj = v[:WIDTH].T
    scale = ((x[tr] - mean) @ proj).std(0)

    def prepare(arr):
        return ((arr[:, :-1] / 16.0 - mean) @ proj / scale + 2.0).astype("float32"), arr[:, -1].astype(int)

    return (
        prepare(training[tr]),
        prepare(training[va]),
        prepare(test),
        dict(center=mean, projection=proj, scale=scale, pedestal=2.0, train_idx=tr, val_idx=va),
    )


class OpticalNet(nn.Module):
    def __init__(self):
        super().__init__()
        self.layers = nn.ParameterList([nn.Parameter(torch.empty(WIDTH, WIDTH)) for _ in range(DEPTH)])
        self.biases = nn.Parameter(torch.zeros((DEPTH, WIDTH)))
        self.readout = nn.Linear(WIDTH, 10)
        for p in self.layers:
            with torch.no_grad():
                p.copy_(torch.eye(WIDTH) + 0.035 * torch.randn_like(p))

    def forward(self, x, noise=0, gen=None):
        for w, b in zip(self.layers, self.biases):
            if noise:
                w = w + noise * torch.randn(w.shape, generator=gen) * w.detach().square().mean().sqrt()
            x = (x @ w.T).abs() + b
        return self.readout(x)


def train():
    torch.set_num_threads(1)
    (x, y), (v, yv), _, meta = data()
    np.savez_compressed(OUT / "preprocessing.npz", **meta)
    x, y, v, yv = map(torch.as_tensor, (x, y, v, yv))
    records = []
    for seed in SEEDS:
        for method, noise in (("clean", 0.0), ("noise", 0.06)):
            torch.manual_seed(seed)
            gen = torch.Generator().manual_seed(seed + 131)
            perm = torch.Generator().manual_seed(seed + 125)
            model = OpticalNet()
            opt = torch.optim.AdamW(model.parameters(), lr=0.0015, weight_decay=0.0002)
            best = np.inf
            for epoch in range(1, 101):
                if epoch in (60, 85):
                    for group in opt.param_groups:
                        group["lr"] *= 0.4
                for ids in torch.randperm(len(x), generator=perm).split(128):
                    opt.zero_grad()
                    loss = nn.functional.cross_entropy(model(x[ids], noise, gen), y[ids])
                    loss.backward()
                    nn.utils.clip_grad_norm_(model.parameters(), 3.0)
                    opt.step()
                with torch.no_grad():
                    scores = model(v)
                    val = float(nn.functional.cross_entropy(scores, yv))
                    acc = float((scores.argmax(1) == yv).float().mean())
                records.append(dict(seed=seed, method=method, epoch=epoch, val_loss=val, val_acc=acc))
                if val < best:
                    best = val
                    np.savez_compressed(
                        OUT / f"weights_{seed}_{method}.npz",
                        w=torch.stack(list(model.layers)).detach().numpy(),
                        b=model.biases.detach().numpy(),
                        readout=model.readout.weight.detach().numpy(),
                        intercept=model.readout.bias.detach().numpy(),
                        epoch=epoch,
                    )
            print(seed, method, "best validation loss", best, flush=True)
    with (OUT / "training.csv").open("w") as f:
        w = csv.DictWriter(f, fieldnames=records[0])
        w.writeheader()
        w.writerows(records)


if __name__ == "__main__":
    train()
