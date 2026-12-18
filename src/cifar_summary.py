"""Recompute all physical and task contrasts from paired scores, without PyTorch."""

import argparse
from pathlib import Path

import numpy as np
import pandas as pd
from scipy.special import logsumexp

OUT = Path(__file__).resolve().parents[1] / "results" / "cifar_resnet"
OPT = ["d2_per_mode", "relative_conv_error", "predicted_gain", "estimation_penalty", "lo_residual_rms"]
BOOT = np.random.default_rng(765919).multinomial(32, [1 / 32] * 32, size=10000)


def estimate(x, n=None):
    """Reuse whole image/field blocks. Each block already averages the paired model seeds."""
    x = np.asarray(x, dtype=float)
    assert x.shape == (32,) and np.isfinite(x).all()
    if n is None:
        n = np.ones_like(x)
    sample = BOOT @ (x * n) / (BOOT @ n)
    lo, hi = np.quantile(sample, [0.025, 0.975])
    return np.average(x, weights=n), lo, hi


def put(target, name, array, n=None):
    target[name], target[name + "_lo"], target[name + "_hi"] = estimate(array, n)


def blocks(scores, y, draw):
    z = scores.astype(np.float64)
    assert z.shape == (len(y), 10) and np.isfinite(z).all()
    correct = z.argmax(1) == y
    loss = logsumexp(z, axis=1) - z[np.arange(len(y)), y]
    n = np.bincount(draw)
    assert n.shape == (32,) and n.min() > 0
    return pd.DataFrame(
        {
            "draw": np.arange(32),
            "count": n,
            "correct": np.bincount(draw, weights=correct),
            "nll_sum": np.bincount(draw, weights=loss),
        }
    )


def frame(partial):
    ref = np.load(OUT / "test_assignment.npz")
    y, grp = ref["labels"], ref["draw"]
    assert len(y) == 10000 and (np.bincount(y) == 1000).all()
    a = []
    for path in sorted(OUT.glob("scores_*.npz")):
        tag = path.stem[7:]
        seed, tr, ust, lev = tag.split("_")
        u, level = int(ust[1:]) / 100, int(lev[1:]) / 1000
        if partial and (u, level) != (0.30, 0.02):
            continue
        if tr != "combined":
            optics = pd.read_csv(OUT / f"optics_{tag}.csv")
            assert (optics.u == u).all() and (optics.level == level).all()
            assert (optics.training == tr).all() and (optics.seed == int(seed)).all()
        with np.load(path) as f:
            for key, z in zip(f["policies"], f["scores"]):
                table = blocks(z, y, grp)
                if tr != "combined":
                    selected = optics.loc[optics.policy == key, ["draw", *OPT, "filter_sha256"]]
                    table = table.merge(selected, on="draw", how="left", validate="1:1")
                    assert not table.isna().any().any()
                a.append(table.assign(seed=int(seed), training=tr, u=u, level=level, policy=key))
    for path in sorted(OUT.glob("nominal_*.npy")):
        _, seed, tr = path.stem.split("_")
        a.append(
            blocks(np.load(path), y, grp).assign(
                seed=int(seed), training=tr, u=0.30, level=0.0, policy="digital"
            )
        )
    df = pd.concat(a, ignore_index=True)
    assert not df.duplicated(["seed", "training", "level", "u", "policy", "draw"]).any()
    frozen = df.groupby(["seed", "training"]).filter_sha256.nunique()
    assert (frozen.drop(index="combined", level=1, errors="ignore") == 1).all()
    if not partial:
        assert len(df) == (156 + 12 + 6) * 32
        assert (df.groupby(["seed", "training", "u", "level", "policy"])["count"].sum() == 10000).all()
    return df


def means(df):
    group = ["training", "u", "level", "policy", "draw"]
    mean = df.groupby(group, as_index=False).mean(numeric_only=True)
    mean["accuracy"] = 100 * mean.correct / mean["count"]
    mean["nll"] = mean.nll_sum / mean["count"]
    summary, contrasts = [], []
    for (tr, u, l), sub in mean.groupby(group[:3]):
        key = {"training": tr, "u": u, "level": l}
        pol = {}
        for policy, data in sub.groupby("policy"):
            v = data.sort_values("draw")
            assert np.array_equal(v.draw, np.arange(32))
            n = v["count"].to_numpy()
            row = {**key, "policy": policy}
            for col in ["accuracy", "nll"]:
                put(row, col, v[col].to_numpy(), n)
            if not v.d2_per_mode.isna().any():
                for col in OPT:
                    put(row, col, v[col].to_numpy())
            pol[policy] = v.reset_index(drop=True)
            summary.append(row)
        for policy, control in [
            ("interior", "port"),
            ("interior", "bare"),
            ("interior", "fixed_mid"),
            ("full", "interior"),
            ("port", "bare"),
            ("bare", "off"),
        ]:
            if not {policy, control}.issubset(pol):
                continue
            row = {**key, "policy": policy, "control": control}
            a, b = pol[policy], pol[control]
            put(row, "delta_pp", a.accuracy - b.accuracy, n)
            put(row, "delta_nll", a.nll - b.nll, n)
            row["positive_blocks"] = int((a.accuracy > b.accuracy).sum())
            if not a.d2_per_mode.isna().any():
                gains = a.predicted_gain - b.predicted_gain
                measured = b.d2_per_mode - a.d2_per_mode
                put(row, "predicted_gain", gains)
                put(row, "finite_gain", measured)
                put(row, "conv_error_drop", b.relative_conv_error - a.relative_conv_error)
                row["ordering_matches"] = (
                    int(((gains * measured) > 0).sum()) if gains.abs().max() > 0 else np.nan
                )
            contrasts.append(row)
    for (u, l, pol), s in mean[mean.training.isin(["clean", "noise"])].groupby(["u", "level", "policy"]):
        aa = s[s.training == "noise"].sort_values("draw")
        bb = s[s.training == "clean"].sort_values("draw")
        if len(aa) == len(bb) == 32:
            row = {"training": "noise_minus_clean", "u": u, "level": l, "policy": pol, "control": pol}
            for nm, col in [("delta_pp", "accuracy"), ("delta_nll", "nll")]:
                put(row, nm, aa[col].to_numpy() - bb[col].to_numpy(), aa["count"].to_numpy())
            contrasts.append(row)
    return pd.DataFrame(summary), pd.DataFrame(contrasts)


def panel():
    d = np.load(OUT / "fixed_panel.npz")
    labels = np.load(OUT / "test_assignment.npz")["labels"][d["test_index"]]
    assert (np.bincount(labels) == 100).all() and len(np.unique(d["test_index"])) == 1000
    z = d["scores"].astype(float)
    assert z.shape == (2, 32, 1000, 10) and list(d["policies"]) == ["port", "interior"]
    acc = (z.argmax(3) == labels).mean(2) * 100
    loss = (logsumexp(z, axis=3) - z[:, :, np.arange(1000), labels]).mean(2)
    rows = {"port": acc[0], "interior": acc[1], "delta_pp": acc[1] - acc[0], "delta_nll": loss[1] - loss[0]}
    pd.DataFrame(dict(draw=d["draw"], **rows)).to_csv(OUT / "panel_draws.csv", index=False)
    info = {"positive_blocks": int((acc[1] > acc[0]).sum())}
    for k, v in rows.items():
        put(info, k, v)
    pd.DataFrame([info]).to_csv(OUT / "panel.csv", index=False)
    print("fixed-panel paired effect", info["delta_pp"], info["delta_pp_lo"], info["delta_pp_hi"])


def main(partial=False):
    df = frame(partial)
    summary, contrasts = means(df)
    print(
        summary[["training", "u", "level", "policy", "accuracy", "nll", "d2_per_mode"]]
        .round(5)
        .to_string(index=False)
    )
    print(contrasts.query('policy=="interior" and control=="port"').round(5).to_string(index=False))
    if (OUT / "fixed_panel.npz").exists():
        panel()
    if not partial:
        byseed = df.groupby(["seed", "training", "u", "level", "policy"], as_index=False)[
            ["count", "correct", "nll_sum"]
        ].sum()
        byseed["accuracy"] = 100 * byseed.correct / byseed["count"]
        byseed["nll"] = byseed.nll_sum / byseed["count"]
        for name, table in [
            ("summary", summary),
            ("contrasts", contrasts),
            ("by_seed", byseed),
            ("blocks", df),
        ]:
            table.to_csv(OUT / (name + ".csv"), index=False, float_format="%.11g")


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--partial", action="store_true")
    main(ap.parse_args().partial)
