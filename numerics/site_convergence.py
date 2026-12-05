"""Controlled finite-array test of the terminal-site theorem on the rival branch."""
import argparse
import csv
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess
import tempfile

from run import ROOT, header


SIZES = (2**16, 2**18, 2**20, 2**22)
MEMORIES = (13, 25, 49)
INVERSE_LOADS = (16, 24, 32, 40, 48)
REPLICATES = 32
RAW = ROOT / "results/site-convergence.csv"


def design():
    for ni, n in enumerate(SIZES):
        for pi, p in enumerate(MEMORIES):
            for s in range(REPLICATES):
                # Share the pattern bank and update order only across the five loads.
                seed = 4_800_000 + 10_000*ni + 100*pi + s
                for inv in INVERSE_LOADS:
                    yield (n, (p-1)*inv, p, 0, 13, 20, n, seed, 1)


def simulate(workers):
    jobs = list(design())
    with tempfile.TemporaryDirectory(dir=RAW.parent) as tmp:
        exe = Path(tmp) / "recall"
        subprocess.run(["c++", "-O3", "-std=c++17", str(ROOT/"numerics/recall.cpp"), "-o", str(exe)], check=True)

        def run_one(args):
            line = subprocess.check_output([str(exe), *map(str, args)], text=True)
            counts = tuple(map(int, line.strip().split(",")))
            if counts[:9] != args or len(counts) != len(header.split(",")):
                raise ValueError(f"Unexpected simulator output for {args}")
            return line

        out = Path(tmp) / RAW.name
        with ThreadPoolExecutor(workers) as pool, out.open("w") as dest:
            print(header, file=dest)
            for index, line in enumerate(pool.map(run_one, jobs), start=1):
                dest.write(line)
                if index % (REPLICATES * len(INVERSE_LOADS)) == 0:
                    dest.flush()
                    print(f"Completed {index}/{len(jobs)}", flush=True)
        out.replace(RAW)


def verify_examples():
    """Reconstruct the fields and check both endpoints site by site in nine banks."""
    import numpy as np

    with RAW.open() as source:
        rows = list(csv.DictReader(source))
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp) / "recall"
        subprocess.run(["c++", "-O3", "-std=c++17", str(ROOT/"numerics/recall.cpp"), "-o", str(exe)], check=True)
        checked = 0
        for row in rows:
            n, d, p, k, a, b, banks, seed, origin = (int(row[key]) for key in header.split(",")[:9])
            if n != SIZES[0] or seed % 100 != 0 or d//(p-1) not in (16, 32, 48):
                continue
            args = (n, d, p, k, a, b, banks, seed, origin)
            lines = subprocess.check_output([str(exe), *map(str, args), "audit"]).splitlines()
            x, y = [np.fromstring(v, sep=" ", dtype=np.int64).reshape(n, p) for v in lines[:2]]
            field, field2, start, s, t = [np.fromstring(v, sep=" ", dtype=np.int64) for v in lines[2:7]]
            assert np.all(y[:, 0] == 1) and np.array_equal(start, x[:, 1])
            prefix = np.vstack([np.zeros(p, dtype=np.int64), np.cumsum(np.vstack([y, y[:d-1]]), axis=0)])
            recomputed = np.einsum("ij,ij->i", x, prefix[d:]-prefix[:-d])
            assert np.array_equal(field, recomputed) and np.array_equal(field2, recomputed)
            L = b*d + a*start*recomputed < 0
            for j, state in enumerate((s, t), start=1):
                local = b*d*(x @ (x.T @ state) - p*state) + a*n*recomputed
                assert np.all(state*local >= 0)
                F = state != start
                for key, count in (("e", F.sum()), ("raw", L.sum()), ("dis", (F != L).sum())):
                    assert int(row[f"{key}{j}"]) == count
            assert int(row["both"]) == np.count_nonzero((s != start) & (t != start))
            assert int(row["targeterr"]) == np.count_nonzero(s != x[:, 0])
            checked += 1
    assert checked == 9
    print(f"Reconstructed cue fields, counts and terminal stability for {checked} banks and both schedules.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workers", type=int, default=4)
    parser.add_argument("--verify-examples", action="store_true", help="check saved counts against reconstructed fields")
    args = parser.parse_args()
    if args.workers <= 0:
        parser.error("--workers must be positive")
    if args.verify_examples:
        verify_examples()
    else:
        simulate(args.workers)
