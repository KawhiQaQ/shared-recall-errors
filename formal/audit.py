"""Rebuild local proof modules from source against the pinned dependency checkout."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
LAKE = shutil.which("lake") or str(Path.home() / ".elan/bin/lake")


def run(args, cwd):
    return subprocess.run(args, cwd=cwd, capture_output=True, text=True, check=True).stdout


def main():
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    packages = (ROOT / manifest["packagesDir"]).resolve()
    lines = []
    for pkg in manifest["packages"]:
        path = packages / pkg["name"]
        revision = run(["git", "rev-parse", "HEAD"], path).strip()
        if revision != pkg["rev"] or run(["git", "status", "--porcelain", "--untracked-files=no"], path):
            raise RuntimeError(f"Dependency source differs from lockfile: {pkg['name']}")
        lines.append(f"{pkg['name']} {revision}")
    with tempfile.TemporaryDirectory(prefix="recall-routing-proof-") as temp:
        directory = Path(temp)
        paths = sorted(ROOT.glob("*.lean")) + sorted((ROOT / "Routing").glob("*.lean"))
        for src in paths + [ROOT / f for f in ("lean-toolchain", "lakefile.toml", "lake-manifest.json")]:
            dst = directory / src.relative_to(ROOT)
            dst.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(src, dst)
        (directory / ".lake").mkdir()
        os.symlink(packages, directory / ".lake/packages")
        targets = ["Cue", "Routing", *("Routing." + src.stem for src in paths if src.parent.name == "Routing")]
        build = run([LAKE, "build", *targets], directory)
        if "declaration uses 'sorry'" in build:
            raise RuntimeError("Fresh build found an unfinished proof")
        versions = run([LAKE, "env", "lean", "--version"], directory).strip()
        output = run([LAKE, "env", "lean", "Audit.lean"], directory)
        declared = re.findall(r"^#print axioms (\S+)$", (directory / "Audit.lean").read_text(), re.M)
        results = re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", output, re.M)
        if len(declared) != len(results):
            raise RuntimeError("Proof audit output does not match the declared audit list")
        coverage = re.search(r"^PROJECT_AUDIT (\d+) modules, (\d+) theorem declarations$", output, re.M)
        if not coverage or int(coverage[1]) != len(targets) or int(coverage[2]) < len(results):
            raise RuntimeError("The axiom scan did not cover the complete project")
        for name, (actual, axioms) in zip(declared, results):
            if not (actual == name or actual == "Cue.Routing." + name):
                raise RuntimeError(f"Unexpected audited theorem: {actual}")
            if set(axioms.split(", ")) - ALLOWED:
                raise RuntimeError(f"Unexpected proof dependency for {actual}: {axioms}")
        report = [
            versions, "Fresh project build; dependency .olean cache reused.",
            "Verified dependency Git commits and clean tracked source trees.", *lines,
            "", "Local proof sources (SHA-256)",
            *(f"{hashlib.sha256((directory / src.relative_to(ROOT)).read_bytes()).hexdigest()}  {src.relative_to(ROOT)}" for src in paths),
            "", build.rstrip().splitlines()[-1], "",
            "Target specifications and the axiom closures of the proofs, including the three final witnesses.",
            output.rstrip(), "",
        ]
        (ROOT.parent / "results").mkdir(exist_ok=True)
        (ROOT.parent / "results/lean-audit.txt").write_text("\n".join(report))
        (ROOT.parent / "results/lean-build.txt").write_text(build)
        print(f"Checked {len(results)} named entries and scanned {coverage[2]} theorem declarations "
              f"in {coverage[1]} local modules against {len(lines)} pinned dependencies.")


if __name__ == "__main__":
    main()
