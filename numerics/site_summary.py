"""Pool site counts and bootstrap whole pattern banks for the finite-size study."""
import csv

import numpy as np
from scipy.special import ndtr

from site_convergence import INVERSE_LOADS, MEMORIES, RAW, REPLICATES, ROOT, SIZES, design


BOOTSTRAPS = 20_000


def read_counts():
    with RAW.open() as source:
        rows = [{k: int(v) for k, v in row.items()} for row in csv.DictReader(source)]
    expected = list(design())
    if len(rows) != len(expected):
        raise ValueError("Incomplete site-convergence grid")
    groups = {}
    for r, job in zip(rows, expected):
        key = tuple(r[k] for k in ("n", "d", "p", "k", "a", "b", "banks", "seed", "origin"))
        if key != job:
            raise ValueError(f"Grid or seed mismatch at {key}")
        n, d, p = key[:3]
        assert r["raw1"] == r["raw2"] == r["rawboth"]
        for j in (1, 2):
            f, l, mis = (r[f"{k}{j}"] for k in ("e", "raw", "dis"))
            assert (f+l-mis) % 2 == 0
            common = (f+l-mis)//2
            assert max(0, f+l-n) <= common <= min(f, l)
        assert max(0, r["e1"]+r["e2"]-n) <= r["both"] <= min(r["e1"], r["e2"])
        assert r["rivalerr"] == r["e1"]
        groups.setdefault((n, p, d//(p-1)), []).append(r)
    return groups


def load_cell(rows, draws):
    def column(key):
        return np.array([r[key] for r in rows])

    n, d, p = (rows[0][k] for k in ("n", "d", "p"))
    ref, terminal, mismatch = (column(k) for k in ("raw1", "e1", "dis1"))
    den = int(ref.sum())
    boot_den = ref[draws].sum(axis=1)
    if den == 0 or np.any(boot_den == 0):
        raise ValueError(f"Undefined pooled ratio or bootstrap ratio at n={n}, d={d}, P={p}")
    boot = mismatch[draws].sum(axis=1)/boot_den
    lo, hi = np.quantile(boot, [.025, .975])
    unpredicted = (mismatch+terminal-ref)//2
    predicted_only = mismatch-unpredicted
    alpha = (p-1)/d
    # Rival Gaussian tail mixture at g=13/20.
    q = (ndtr(-(7/13)/np.sqrt(alpha)) + ndtr(-(33/13)/np.sqrt(alpha)))/2
    out = dict(n=n, p=p, d=d, inverse_load=d//(p-1), alpha=alpha, pattern_draws=len(rows),
               reference=den, terminal=int(terminal.sum()), mismatch=int(mismatch.sum()),
               unpredicted=int(unpredicted.sum()), predicted_only=int(predicted_only.sum()),
               mismatch_per_reference=mismatch.sum()/den, lo=lo, hi=hi,
               empty_reference=int(np.sum(ref == 0)),
               median_ratio_nonempty=float(np.median(mismatch[ref > 0]/ref[ref > 0])),
               reference_per_draw=den/len(rows), gaussian_q=q,
               mismatch_per_nq=mismatch.sum()/(len(rows)*n*q),
               target_within_tenth=int(np.sum(10*column("targeterr") <= n)),
               rival_within_tenth=int(np.sum(10*terminal <= n)),
               schedules_disagree=int(np.sum(terminal+column("e2") != 2*column("both"))))
    return out, boot


def summarize():
    groups = read_counts()
    results = []
    for ni, n in enumerate(SIZES):
        for pi, p in enumerate(MEMORIES):
            # Each bank index denotes the same X, Y and update order at every load.
            rng = np.random.default_rng(871119 + ni*len(MEMORIES) + pi)
            draws = rng.integers(REPLICATES, size=(BOOTSTRAPS, REPLICATES))
            cells = {inv: load_cell(groups[n, p, inv], draws) for inv in INVERSE_LOADS}
            baseline, baseline_boot = cells[32]
            for row, boot in cells.values():
                lo, hi = np.quantile(boot-baseline_boot, [.025, .975])
                row.update(change_from_inv32=row["mismatch_per_reference"]-baseline["mismatch_per_reference"],
                           change_lo=lo, change_hi=hi)
                results.append(row)
    with (ROOT/"results/site-convergence-summary.csv").open("w", newline="") as out:
        writer = csv.DictWriter(out, fieldnames=results[0].keys())
        writer.writeheader()
        writer.writerows(results)
    return results


if __name__ == "__main__":
    summary = summarize()
    print(f"Checked {len(summary)} cells and {REPLICATES} banks per cell.")
