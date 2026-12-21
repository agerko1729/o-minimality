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


def main():
    print(f"Finite checks on {platform.system()}, Python {platform.python_version()}.", flush=True)
    check_files()
    for command in (
        "scripts/proof_guide.py --check",
        "scripts/check_docs.py",
        "-m unittest scripts.test_check_docs scripts.test_check_extensions scripts.test_period_index",
        "-m scripts.check_period_subset",
        "papers/kneser/check_sources.py",
        "papers/speissegger/checks/check_package.py",
        "papers/sharp-ln/checks/run_checks.py",
        "papers/sharp-periods/checks/check_index.py --all --test-mutations",
        "papers/sharp-periods/checks/check_constants.py",
        "papers/sharp-periods/checks/check_new.py",
    ):
        print("\npython " + command, flush=True)
        subprocess.run([sys.executable, *command.split()], cwd=ROOT, check=True)
    print("All finite Python checks passed. No Lean build or kernel replay was performed.")


if __name__ == "__main__":
    main()
