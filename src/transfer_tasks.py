"""Train the two width-32 transfer benchmarks on official image and participant splits."""

import argparse
from concurrent.futures import ProcessPoolExecutor
import gzip
import hashlib
import io
import os
from pathlib import Path
import urllib.request
import zipfile
import numpy as np
import torch
from torch import nn
from sklearn.model_selection import train_test_split
from .soi_operator import write_csv

OUT = Path(__file__).resolve().parents[1] / "results" / "blind_tasks"
CACHE = Path(
    os.environ.get("PHOTONIC_DATA", str(Path.home() / ".cache" / "photonic-mesh-drift"))
)
SEEDS = (17, 31, 67)
FASHION = {
    "train-images-idx3-ubyte.gz": "8d4fb7e6c68d591d4c3dfef9ec88bf0d",
    "train-labels-idx1-ubyte.gz": "25c81989df183df01b3e8a0aad5dffbe",
    "t10k-images-idx3-ubyte.gz": "bef4ecab320f06d8554ea6380940ec79",
    "t10k-labels-idx1-ubyte.gz": "bb300cfdad3c16e7a12a480ee83cd310",
}
HAR_URL = "https://archive.ics.uci.edu/static/public/240/human+activity+recognition+using+smartphones.zip"


def acquire(name, url):
    path = CACHE / name
    if not path.exists():
        with urllib.request.urlopen(url, timeout=120) as src:
            data = src.read()
        tmp = path.with_suffix(".download")
        tmp.write_bytes(data)
        tmp.replace(path)
    return path.read_bytes()


def prepare(task):
    CACHE.mkdir(parents=True, exist_ok=True)
    OUT.mkdir(parents=True, exist_ok=True)
    prep_path = OUT / f"preprocess_{task}.npz"
    if task == "fashion":
        fields = []
        for name, digest in FASHION.items():
            data = acquire(
                name,
                "https://raw.githubusercontent.com/zalandoresearch/fashion-mnist/master/data/fashion/" + name,
            )
            if hashlib.md5(data).hexdigest() != digest:
                raise ValueError(f"Bad official file {name}")
            raw = gzip.decompress(data)
            fields.append(
                np.frombuffer(raw, np.uint8, offset=16).reshape(-1, 784)
                if "images" in name
                else np.frombuffer(raw, np.uint8, offset=8)
            )
        x, y, x_test, y_test = fields
        tr, va = train_test_split(np.arange(len(y)), test_size=5000, random_state=4733, stratify=y)
        if prep_path.exists():
            # Reuse the eigenvector signs and ordering used by previous training runs.
            with np.load(prep_path) as prep:
                tr, va = prep["train_indices"], prep["val_indices"]
                center, proj, scale = prep["center"], prep["projection"], prep["scale"]
        else:
            mat = x[tr].astype(np.float64) / 255
            center = mat.mean(0)
            mat -= center
            val, vec = np.linalg.eigh(mat.T @ mat / len(tr))
            proj = vec[:, -32:][:, ::-1]
            scale = np.sqrt(val[-32:][::-1])

        def features(arr):
            return (((arr / 255.0 - center) @ proj) / scale + 2).astype("float32")

        x, x_test = features(x), features(x_test)
        meta = dict(center=center, projection=proj, scale=scale)
    else:
        raw = acquire("har.zip", HAR_URL)
        if (
            hashlib.sha256(raw).hexdigest()
            != "c00b803081a5c797cd5e4b83700a9810b38d53d9d84e01917e090e1fdbc81031"
        ):
            raise ValueError("Bad UCI HAR archive")
        with zipfile.ZipFile(io.BytesIO(raw)) as outer:
            inner = outer.read("UCI HAR Dataset.zip")
        with zipfile.ZipFile(io.BytesIO(inner)) as data:

            def read(part):
                prefix = "UCI HAR Dataset/" + part + "/"

                def load(member, typ):
                    with data.open(prefix + member) as f:
                        return np.loadtxt(f, dtype=typ)

                waves = [
                    load(f"Inertial Signals/{name}_{axis}_{part}.txt", np.float32)
                    for name in ("body_acc", "body_gyro", "total_acc")
                    for axis in ("x", "y", "z")
                ]
                return (
                    np.stack(waves, axis=-1),
                    load(f"y_{part}.txt", int) - 1,
                    load(f"subject_{part}.txt", int),
                )

            x, y, sub = read("train")
            x_test, y_test, test_sub = read("test")
        assert not set(sub) & set(test_sub)
        held = np.random.default_rng(4733).choice(np.unique(sub), size=4, replace=False)
        va = np.flatnonzero(np.isin(sub, held))
        tr = np.flatnonzero(~np.isin(sub, held))
        center = x[tr].mean((0, 1), dtype=np.float64)
        scale = x[tr].std((0, 1), dtype=np.float64)

        def features(arr):
            return ((arr - center) / scale).astype(np.float32).reshape(-1, 8, 144)

        x, x_test = features(x), features(x_test)
        meta = dict(
            center=center,
            scale=scale,
            val_subjects=held,
            test_subjects=np.unique(test_sub),
            archive_sha256=hashlib.sha256(raw).hexdigest(),
        )
    assert len(y_test) == (10000 if task == "fashion" else 2947)
    np.savez_compressed(prep_path, **meta, train_indices=tr, val_indices=va)
    np.savez(CACHE / f"prepared_{task}.npz", x=x[tr], y=y[tr], v=x[va], yv=y[va], test=x_test, yt=y_test)
    print(task, len(tr), len(va), len(y_test), flush=True)


class Fashion(nn.Module):
    def __init__(self):
        super().__init__()
        self.w = nn.Parameter(torch.eye(32)[None].repeat(10, 1, 1) + 0.035 * torch.randn(10, 32, 32))
        self.b = nn.Parameter(torch.zeros(10, 32))
        self.readout = nn.Linear(32, 10)

    def forward(self, x, w=None):
        for matrix, b in zip(self.w if w is None else w, self.b):
            x = (x @ matrix.T).abs() + b
        return self.readout(x)


class Activity(nn.Module):
    """One pre-LN four-head Transformer block. Only the CLS row is read out."""

    def __init__(self):
        super().__init__()
        self.embed = nn.Linear(144, 32)
        self.cls = nn.Parameter(0.1 * torch.randn(1, 1, 32))
        self.pos = nn.Parameter(0.03 * torch.randn(1, 9, 32))
        self.ln = nn.LayerNorm(32)
        self.ln_ff = nn.LayerNorm(32)
        self.final = nn.LayerNorm(32)
        self.w = nn.Parameter(torch.empty(4, 32, 32))
        for w in self.w:
            nn.init.xavier_uniform_(w)
        self.ff = nn.Sequential(nn.Linear(32, 64), nn.GELU(), nn.Linear(64, 32))
        self.readout = nn.Linear(32, 6)

    def tokens(self, x):
        h = torch.cat((self.cls.expand(len(x), -1, -1), self.embed(x)), 1) + self.pos
        return self.ln(h), h[:, 0]

    def attention(self, tokens, cls, w, ablation=None):
        q = (tokens[:, :1] @ w[0].T).reshape(-1, 1, 4, 8).transpose(1, 2)
        k = (tokens @ w[1].T).reshape(-1, 9, 4, 8).transpose(1, 2)
        v = (tokens @ w[2].T).reshape(-1, 9, 4, 8).transpose(1, 2)
        p = ((q @ k.transpose(-2, -1)) / np.sqrt(8.0)).softmax(-1)
        if ablation == "uniform":
            p = torch.ones_like(p) / 9
        z = (p @ v).reshape(-1, 32) @ w[3].T
        h = cls if ablation == "off" else cls + z
        return self.readout(self.final(h + self.ff(self.ln_ff(h))))

    def forward(self, x, w=None):
        return self.attention(*self.tokens(x), self.w if w is None else w)


def model_for(task):
    return Fashion() if task == "fashion" else Activity()


def load_checkpoint(task, seed, method):
    model = model_for(task)
    with np.load(OUT / f"{task}_{seed}_{method}.npz") as d:
        model.load_state_dict({k: torch.from_numpy(d[k]) for k in model.state_dict()})
    return model.eval()


def train(item):
    task, seed, method = item
    torch.set_num_threads(1)
    torch.manual_seed(seed)
    perm = torch.Generator().manual_seed(7881 + seed)
    rng = torch.Generator().manual_seed(5457 + seed)
    with np.load(CACHE / f"prepared_{task}.npz") as d:
        x, y, v, yv = [torch.from_numpy(d[k]) for k in ("x", "y", "v", "yv")]
    y = y.long()
    yv = yv.long()
    model = model_for(task)
    epochs, batch = (48, 512) if task == "fashion" else (50, 128)
    opt = torch.optim.AdamW(model.parameters(), lr=0.0015, weight_decay=0.0003)
    scheduler = torch.optim.lr_scheduler.CosineAnnealingLR(opt, epochs, eta_min=0.00012)
    rows = []
    best = float("inf")
    for ep in range(1, epochs + 1):
        for ids in torch.randperm(len(x), generator=perm).split(batch):
            w = model.w
            if method == "noise":
                w = w + 0.06 * w.detach().square().mean((1, 2), keepdim=True).sqrt() * torch.randn(
                    w.shape, generator=rng
                )
            opt.zero_grad()
            loss = nn.functional.cross_entropy(model(x[ids], w), y[ids])
            loss.backward()
            nn.utils.clip_grad_norm_(model.parameters(), 3.0)
            opt.step()
        scheduler.step()
        with torch.no_grad():
            z = torch.cat([model(xx) for xx in v.split(512)])
            loss = nn.functional.cross_entropy(z, yv).item()
            acc = (z.argmax(1) == yv).float().mean().item()
        rows.append(dict(epoch=ep, val_loss=loss, val_accuracy=acc))
        if loss < best:
            best = loss
            np.savez_compressed(
                OUT / f"{task}_{seed}_{method}.npz",
                **{k: w.detach().numpy() for k, w in model.state_dict().items()},
                epoch=ep,
            )
    write_csv(OUT / f"val_{task}_{seed}_{method}.csv", rows)
    print(task, seed, method, min(rows, key=lambda r: r["val_loss"]), flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("task", choices=["fashion", "har"])
    p.add_argument("--prepare-only", action="store_true")
    p.add_argument("--workers", type=int, default=3)
    args = p.parse_args()
    prepare(args.task)
    if not args.prepare_only:
        with ProcessPoolExecutor(args.workers) as pool:
            list(pool.map(train, [(args.task, s, m) for s in SEEDS for m in ("clean", "noise")]))
