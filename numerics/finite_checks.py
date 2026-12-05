"""Reproduce finite shell, shared-input and two-copy readout checks."""
import csv
import json
import subprocess
import tempfile
from collections import Counter
from itertools import product
from pathlib import Path

import numpy as np
from scipy.special import ndtr

from analyze import exact_reference
from audit_limits import shared_fraction

ROOT = Path(__file__).resolve().parents[1]
RESULTS = ROOT / "results"


def records(name):
    with (RESULTS / name).open() as source:
        return list(csv.DictReader(source))


def shell_lower_numerators(x, z, field, d, a, b):
    """Entry m-1 bounds (H(s)-H(z))/2 below, in units of 1/(b*d*n)."""
    n, p = x.shape
    margins = z * (b*d*(x @ (x.T @ z)) + a*n*field)
    m = np.arange(1, n+1, dtype=np.int64)
    return np.cumsum(np.sort(margins)) - b*d*p*m*m


def exhaustive_checks():
    n, p, d, a, b = 7, 3, 3, 1, 2
    rng = np.random.default_rng(23341)
    states = np.array(list(product([-1, 1], repeat=n)), dtype=np.int64)
    for _ in range(20):
        x = rng.choice([-1, 1], (n, p))
        z = x[:, 1]
        field = rng.integers(-d*p, d*p+1, n)
        radius = np.sum(states != z, axis=1)
        scores = -b*d*((states @ x)**2).sum(axis=1) - 2*a*n*(states @ field)
        delta = scores - scores[radius == 0].item()
        bounds = shell_lower_numerators(x, z, field, d, a, b)
        assert np.all(delta[radius > 0] >= 4*bounds[radius[radius > 0]-1])
    # Independent exact enumeration of E[(sum_S y)^2 (sum_T y)^2].
    signs = np.array(list(product([-1, 1], repeat=6)))
    for overlap in range(4):
        first = signs[:, :3].sum(axis=1)**2
        second = signs[:, 3-overlap:6-overlap].sum(axis=1)**2
        assert np.mean(first*second) - np.mean(first)*np.mean(second) == 2*overlap*(overlap-1)


def inspect_sample(exe, seed, banks, d, original):
    n, p, a, b = 32768, 24, 1, 2
    command = [str(exe), *map(str, [n, d, p, 0, a, b, banks, seed, 1]), "audit"]
    lines = subprocess.check_output(command).splitlines()
    x = np.fromstring(lines[0], sep=" ", dtype=np.int64).reshape(n, p)
    inputs = np.fromstring(lines[1], sep=" ", dtype=np.int64).reshape(n, p)
    field = np.fromstring(lines[2], sep=" ", dtype=np.int64)
    terminal = np.fromstring(lines[5], sep=" ", dtype=np.int64)
    z = x[:, 1]
    rival_distance = int(np.count_nonzero(terminal != z))
    target_distance = int(np.count_nonzero(terminal != x[:, 0]))
    if original is not None:
        assert rival_distance == int(original["rivalerr"])
        assert target_distance == int(original["targeterr"])
    bounds = shell_lower_numerators(x, z, field, d, a, b)
    # A radius at most n/8 also rules out the n/10 target neighbourhood for these samples.
    radii = np.flatnonzero(bounds[:n//8] > 0) + 1
    shell = int(radii[0]) if radii.size else None
    if shell is not None:
        assert rival_distance < shell
        assert np.count_nonzero(z != x[:, 0]) - (shell-1) > n/10
    # Equally spaced banks; cumulative input sums agree with the simulator's cyclic windows.
    starts = np.arange(banks)*n//banks
    extended = np.concatenate([inputs[:, 1:], inputs[:d-1, 1:]])
    prefix = np.vstack([np.zeros(p-1, dtype=np.int64), extended.cumsum(axis=0)])
    coefficients = prefix[starts+d] - prefix[starts]
    sample_power = float(np.sum(coefficients**2)/(banks*d*d))
    return dict(seed=seed, target_distance=target_distance, rival_distance=rival_distance,
                first_certified_radius=shell, mean_power=sample_power)


def comparator():
    rows = [r for r in records("budget.csv") if int(r["n"]) == 1048576 and int(r["a"]) > int(r["b"])]
    counts = {}
    seeds = None
    for mode in ("regular", "half", "quarter"):
        group = sorted((r for r in rows if r["mode"] == mode), key=lambda r: int(r["seed"]))
        current = [int(r["seed"]) for r in group]
        assert len(set(current)) == len(current) == 24
        if seeds is not None:
            assert current == seeds
        seeds = current
        silent = np.array([int(r["both"]) for r in group])
        margins = np.array([int(r["e1"])+int(r["e2"]) for r in group])
        alarms = margins - 2*silent
        sites = len(group)*int(group[0]["n"])
        counts[mode] = dict(sites=sites, silent=int(silent.sum()), flags=int(alarms.sum()),
                            silent_per_million=float(1e6*silent.sum()/sites),
                            flags_per_million=float(1e6*alarms.sum()/sites))
        if mode == "regular":
            baseline = silent
        else:
            paired = silent-baseline
            rng = np.random.default_rng(41237)
            indices = rng.integers(len(group), size=(20000, len(group)))
            draws = 1e6*paired[indices].sum(axis=1)/sites
            counts[mode]["excess_silent_per_million_vs_uniform"] = float(1e6*paired.sum()/sites)
            counts[mode]["paired_percentile_95"] = np.quantile(draws, [.025, .975]).tolist()
    return counts


def gaussian_comparison():
    alpha, c = 23/768, 24/23
    b = np.array([7/13, 33/13])
    tails = ndtr(-b/np.sqrt(alpha))
    gaussian = np.dot(tails, [shared_fraction(t, alpha, c) for t in b])/tails.sum()
    q, joint = exact_reference(24, 768, 24, 13, 20, True)
    return dict(gaussian_finite=float(gaussian), binomial_finite=float(joint/q),
                weak_limit=float(2*ndtr(-b[0]*np.sqrt(c/2))))


def main():
    exhaustive_checks()
    archived = {(int(r["banks"]), int(r["seed"])): r for r in records("routing.csv")
                if (r["n"], r["d"], r["p"], r["a"], r["b"], r["k"], r["origin"])
                == ("32768", "128", "24", "1", "2", "0", "1")}
    seeds = sorted(s for banks, s in archived if banks == 1)
    assert len(seeds) == 24
    groups = []
    with tempfile.TemporaryDirectory() as temp:
        exe = Path(temp)/"recall"
        subprocess.run(["c++", "-O3", "-std=c++17", str(ROOT/"numerics/recall.cpp"), "-o", str(exe)], check=True)
        for d, banks in [(128, 1), (128, 32), (128, 32768), (192, 1), (256, 1), (512, 1)]:
            samples = [inspect_sample(exe, seed, banks, d, archived[banks, seed] if d == 128 else None)
                       for seed in seeds]
            summary = Counter()
            for s in samples:
                summary["inside_target_ball"] += int(s["target_distance"] <= 32768/10)
                summary["exact_target"] += int(s["target_distance"] == 0)
                summary["certified_trapped"] += int(s["first_certified_radius"] is not None)
            groups.append(dict(n=32768, p=24, g=0.5, d=d, banks=banks, summary=dict(summary), samples=samples))
            print(d, banks, dict(summary), flush=True)
    output = dict(shell_and_input=groups, finite_tail_comparison=gaussian_comparison(), comparator=comparator(),
                  exact_checks=dict(shell_instances=20, states_per_instance=128, mask_overlap_cases=4))
    (RESULTS/"finite-checks.json").write_text(json.dumps(output, indent=2)+"\n")
    print(output["finite_tail_comparison"], output["comparator"], flush=True)


if __name__ == "__main__":
    main()
