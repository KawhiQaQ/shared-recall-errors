# Shared recall errors under cue rewiring in a modular associative memory

[Read the manuscript (PDF)](manuscript.pdf)

Two copies of a modular associative memory store the same patterns and use the same recurrent weights. Changing which sources deliver the cue can move the sites that recall the wrong bit. The Lean proofs characterize this movement in the weak-load limit. The CPU simulator measures it in finite arrays by tracking the two sets of terminal defects.

## Check the proofs

Install [elan](https://github.com/leanprover/elan) and Git. The project pins Lean 4.36.0 and the mathlib commit in `formal/`. From the repository root, run

```sh
cd formal
lake exe cache get
lake build
python3 audit.py
cd ..
```

The audit rebuilds the local proofs in a temporary directory, checks the dependency revisions, and scans the axioms of every local theorem. It writes the build log and axiom report to `results/`.

The [model](formal/Routing/Model.lean) defines the state families, defect overlap, and ordered limits. Read the [theorem statements](formal/Routing/Statements.lean) alongside the [three main proofs](formal/Routing/Terminal.lean). They are `terminal_theorem` (localization of terminal defects), `routing_theorem` (shared defects under cue rewiring), and `allocation_theorem` (minimum shared fraction at fixed mean rewiring budget).

## Simulate one pair of arrays

A C++17 compiler is sufficient for a single run. From the repository root, run

```sh
mkdir -p build
c++ -O3 -std=c++17 numerics/recall.cpp -o build/recall
./build/recall 4096 64 12 6 1 2 4096 421 1
```

The arguments are `n d p k a b banks seed origin [mode]`. The example stores 12 patterns on 4,096 sites and replaces 6 of the 64 cue inputs per row. The gain is the ratio `a/b`, here 1/2. The `banks` argument counts distinct source menus. The initial state is the target (`0`), the rival (`1`), or a random state (`2`). The default mode rewires every row. Modes `half` and `quarter` concentrate the same budget on every second or fourth row.

Each run writes one CSV row. After the nine input fields, `e1,e2,both` count defects in each copy and their intersection. The reference is the rival for a rival start with gain below one, and the target otherwise. Thus `both` counts silent target errors when the target is the reference. The full column header is in [run.py](numerics/run.py). A fixed seed can give different update orders across C++ standard libraries.

## Reproduce the finite-array experiments

The drivers use Python 3, NumPy, SciPy, and a C++17 compiler named `c++` on the path. Set up the environment from the repository root.

```sh
python3 -m venv .venv
. .venv/bin/activate
python -m pip install -r requirements.txt
mkdir -p results
```

For a small independent check, run `python numerics/exact.py`. It enumerates every state of arrays with 8 through 16 sites in steps of two and checks the energy change and reachability of each simulated endpoint. For the cross-size rewiring experiment alone, run `python numerics/run.py scaling --workers 2`. It writes one row per realization to `results/scaling.csv`.

The following commands generate the full grids and their summaries. The site-convergence grid reaches 4,194,304 sites and 49 patterns. Its worker count controls how many arrays occupy memory concurrently.

```sh
for grid in routing switch scaling rare weak large
do
    python numerics/run.py "$grid" --workers 2 || exit 1
done
python numerics/controls.py
python numerics/analyze.py
python numerics/budget.py
python numerics/budget_summary.py
python numerics/finite_checks.py
python numerics/ground.py
python numerics/audit_limits.py
python numerics/site_convergence.py --workers 1
python numerics/site_convergence.py --verify-examples
python numerics/site_summary.py
```

`summary.csv` reports shared-defect fractions and finite-field reference values. `budget-summary.csv` compares equal-budget allocations, and `finite-checks.json` gives their silent-error and flag counts. `site-convergence-summary.csv` compares predicted and observed defect sites. All outputs are written under `results/`.

The proof and simulation code is available under the [MIT License](LICENSE).
