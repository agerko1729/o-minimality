"""Finite checks for a fresh checkout. Requires Git and Python 3.11+, no Lean objects."""
import hashlib
from pathlib import Path
import platform
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]


def check_files():
    base = ROOT / "docs" / "receipts" / "e59218c" / "files.sha256"
    required = {line.split("  ")[1] for line in base.read_text(encoding="ascii").splitlines()}
    required.update({"papers/sharp-periods/examples/MarkedLogExample.lean",
                     "papers/sharp-periods/examples/targets.txt"})
    required.update({"papers/sharp-periods/oval/Oval.lean",
                     "papers/sharp-periods/oval/targets.txt",
                     "papers/speissegger/compact/CompactQuestion.lean",
                     "papers/speissegger/compact/CompactGraph.lean",
                     "papers/speissegger/compact/CompactProof.lean",
                     "papers/speissegger/compact/targets.txt",
                     "papers/dulac/formal/SaddleCheck.lean",
                     "papers/dulac/formal/AnalyticSaddle.lean"})
    for directory, files in {
        "speissegger/cyclicity": ("CyclicityLocal.lean", "CyclicityQuestion.lean",
                                 "SignedQuestion.lean", "CyclicityProof.lean", "targets.txt"),
        "speissegger/analytic-lines": ("LineQuestion.lean", "LineProof.lean", "PatchData.lean",
                                       "PatchCover.lean", "PatchImages.lean", "PatchRegular.lean",
                                       "PatchGraph.lean", "PatchSigns.lean", "targets.txt"),
        "speissegger/orientation": ("OrientationQuestion.lean", "OrientationProof.lean", "targets.txt"),
        "dulac/endpoints": ("EndpointDomains.lean", "EndpointExpansion.lean",
                            "EndpointLanguage.lean", "EndpointRules.lean",
                            "EndpointSupply.lean", "EndpointValues.lean", "targets.txt"),
        "sharp-ln/exponential": ("GeneratedExp.lean", "targets.txt"),
        "sharp-ln/leaves": ("LeafCharts.lean", "LeafCosts.lean", "LeafDescent.lean",
                            "LeafGeometry.lean", "LeafProduct.lean", "LeafSources.lean",
                            "LeafStatement.lean", "LeafTables.lean", "LeafWalls.lean", "targets.txt"),
        "sharp-periods/oval-rolle": ("PlaneBezout.lean", "RolleComparison.lean",
                                     "ImplicitGraphs.lean", "GraphCount.lean", "OvalDomain.lean",
                                     "OvalStatement.lean", "OvalComponents.lean", "OvalBound.lean",
                                     "targets.txt"),
        "kneser/jets": ("KneserApprox.lean", "KneserFinite.lean", "KneserGraphHeight.lean",
                        "KneserGrowth.lean", "KneserJets.lean", "KneserRates.lean",
                        "KneserScales.lean", "KneserStage.lean", "KneserTail.lean", "targets.txt"),
        "kneser/supplement": ("KneserVertex.lean", "targets.txt"),
    }.items():
        required.update(f"papers/{directory}/{name}" for name in files)
    receipt = (ROOT / "docs" / "review-files.sha256").read_text(encoding="ascii")
    seen = set()
    for line in receipt.splitlines():
        digest, name = line.split("  ")
        if name not in required or name in seen:
            raise SystemExit(f"Unexpected or duplicate file {name}")
        with (ROOT / name).open("rb") as file:
            if hashlib.file_digest(file, "sha256").hexdigest() != digest:
                raise SystemExit(f"Edition digest mismatch for {name}")
        seen.add(name)
    if required != seen:
        raise SystemExit(f"Missing edition entries {sorted(required - seen)}")
    print(f"Edition file checks passed ({len(seen)}).", flush=True)


def check_tables():
    tables = []
    for file in ("papers/dulac/paper.tex", "papers/speissegger/main.tex"):
        tex = (ROOT / file).read_text(encoding="utf-8")
        start, end = "% BEGIN five endpoint models", "% END five endpoint models"
        if tex.count(start) != 1 or tex.count(end) != 1:
            raise SystemExit(f"No unique endpoint table in {file}")
        tables.append(tex.split(start)[1].split(end)[0])
    if not tables[0].strip() or tables[0] != tables[1]:
        raise SystemExit("The two endpoint tables differ")


def main():
    print(f"Finite checks on {platform.system()}, Python {platform.python_version()}.", flush=True)
    check_files()
    check_tables()
    for command in (
        "scripts/proof_guide.py --check",
        "scripts/check_docs.py",
        "-m unittest scripts.test_check_docs scripts.test_check_extensions scripts.test_period_index scripts.test_check_headlines scripts.test_check_pdfs",
        "-m scripts.check_period_subset",
        "papers/kneser/check_sources.py",
        "papers/speissegger/checks/check_package.py",
        "papers/sharp-ln/checks/run_checks.py",
        "papers/sharp-periods/checks/check_index.py --all --test-mutations",
        "papers/sharp-periods/checks/check_new.py",
    ):
        print("\npython " + command, flush=True)
        subprocess.run([sys.executable, *command.split()], cwd=ROOT, check=True)
    print("All finite Python checks passed. No Lean build or kernel replay was performed.")


if __name__ == "__main__":
    main()
