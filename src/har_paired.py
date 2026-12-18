"""Hold the original HAR weights, disturbances, sensors and screen commands fixed.
Compare fixed and tracked receiver phases and check every fixed-reference count."""
import numpy as np
import pandas as pd
from .attention_reference import OUT, SEEDS, run


def report(data):
    old = pd.concat([pd.read_csv(OUT / f"draws_har_{s}_noise.csv") for s in SEEDS])
    old = old.query("alt == 1 and u == 0.30 and level in [0.02,0.04]").copy()
    old["screen"] = old.policy.map({"bare":"bare","edge2_blind":"edge2","mid2_blind":"mid2"})
    old = old.dropna(subset=["screen"])
    keys = ["seed","level","draw","screen"]
    v = data.query("lo == 'fixed'").merge(old,on=keys,validate="one_to_one",suffixes=("_new","_old"))
    assert len(v) == len(old) == 3 * 2 * 32 * 3
    np.testing.assert_array_equal(v.correct_new, v.correct_old)
    np.testing.assert_array_equal(v.examples_new, v.examples_old)
    print("Matched all",len(v),"fixed-reference counts.")
    boot = np.random.default_rng(9353).integers(32,size=(5000,32))
    rows=[]
    for sample,frame in [("original",data),("independent",pd.concat(
            [pd.read_csv(OUT / f"reference_{s}_noise.csv") for s in SEEDS]))]:
        frame=frame.query("alt == 1 and u == 0.30 and level in [0.02, 0.04]").copy()
        frame["accuracy"]=100*frame.correct/frame.examples
        for level,sub in frame.groupby("level"):
            assert not sub.duplicated(["seed","draw","screen","lo"]).any()
            assert (sub.groupby(["draw","screen","lo"]).size()==3).all()
            x = sub.pivot_table(index="draw",columns=["screen","lo"],values="accuracy")
            assert x.shape==(32,7)
            for ref in ("fixed","tracked"):
                for side in ("bare","edge2","mid2"):
                    arr=x[side,ref].to_numpy()
                    rows.append((sample,level,ref,side,arr.mean(),*np.quantile(arr[boot].mean(1),[.025,.975])))
                arr=(x["mid2",ref]-x["edge2",ref]).to_numpy()
                rows.append((sample,level,ref,"interior_minus_ports",arr.mean(),*np.quantile(arr[boot].mean(1),[.025,.975])))
            arr=(x["mid2","tracked"]-x["mid2","fixed"]).to_numpy()
            rows.append((sample,level,"tracked_minus_fixed","mid2",arr.mean(),*np.quantile(arr[boot].mean(1),[.025,.975])))
    return pd.DataFrame(rows,columns="sample level reference screen estimate low high".split())


if __name__=="__main__":
    raw = pd.DataFrame([row for s in SEEDS for row in run((s,"noise"),paired=True)])
    summary=report(raw)
    print(summary.round(4).to_string(index=False))
    raw.to_csv(OUT/"har_paired.csv",index=False)
    summary.to_csv(OUT/"har_paired_summary.csv",index=False)
