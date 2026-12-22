"""Negative control using the actual proof and a deliberately changed passage condition."""
from __future__ import annotations

import argparse
import os
from pathlib import Path
import subprocess
import tempfile

from build_local import ROOT, FLAGS, digest
from check_certificate import mathlib_path
from compare_statements import block_targets, CORE_TYPE, core_lists
from replay import configure_tools


def make_question(path: Path, mathlib: str, code: str) -> Path:
    """Use a new search path with no compiled objects from any other project."""
    src = Path("Speissegger/TwoConjectures.lean")
    (path / src).parent.mkdir(exist_ok=False, parents=True)
    (path / src).write_text(code, encoding="utf-8", newline="\n")
    env = {**os.environ, "LEAN_PATH": str(path) + os.pathsep + mathlib}
    subprocess.run(["lean", *FLAGS, "-o", str(src.with_suffix(".olean")), str(src)],
                   cwd=path, env=env, check=True)
    header = path / "header.ndjson"
    with header.open("wb") as f:
        subprocess.run(["leanexport", "Speissegger.TwoConjectures", "--",
                        *block_targets([CORE_TYPE])], cwd=path, env=env, check=True, stdout=f)
    return header


def matches(proof: Path, header: Path) -> bool:
    with proof.open("rb") as f, header.open("rb") as g:
        while part := g.read(1 << 20):
            if f.read(len(part)) != part:
                return False
    return header.stat().st_size > 1024


def test(path: Path, mathlib: str, proof: Path) -> None:
    print("Testing proof export with SHA-256", digest(proof), flush=True)
    code = (ROOT / "Speissegger/TwoConjectures.lean").read_text(encoding="utf-8")
    clause = "∀ t ∈ Ioo 0 T, γ t ∈ H"
    if code.count(clause) != 1:
        raise RuntimeError("Cannot locate the locality condition in Next")
    # The closed-interval condition already places every point on the sphere.
    # Requiring membership in the union therefore removes the cell restriction.
    changed = code.replace(clause, clause + " ∪ sphere")
    good = make_question(path / "original", mathlib, code)
    bad = make_question(path / "altered", mathlib, changed)
    if not matches(proof, good) or matches(proof, bad):
        raise RuntimeError("Unexpected result for the statement prefix")
    print("The original statement matched. Removing the cell restriction changed the prefix.",
          flush=True)
    pairs, targets = core_lists(path)
    cmd = ["lean", *FLAGS, "--run", "CheckExport.lean", str(bad),
           str(proof), str(pairs), str(targets)]
    result = subprocess.run(cmd, cwd=ROOT, text=True, encoding="utf-8", capture_output=True)
    msg = (result.stdout + result.stderr).strip()
    print(msg, flush=True)
    if (not result.returncode or "Const does not match" not in msg or
            "Speissegger.Plain.Next" not in msg):
        raise RuntimeError("Lake did not identify the changed definition of Next")
    print("Both comparisons rejected the changed passage condition.", flush=True)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("proof", type=Path, help="the uncompressed .ndjson file")
    ap.add_argument("--mathlib", required=True, type=Path)
    args = ap.parse_args()
    proof = args.proof.resolve()
    mathlib = args.mathlib.resolve()
    os.chdir(ROOT)
    configure_tools()
    os.environ.pop("LEAN_PATH", None)
    (ROOT / ".lake").mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=ROOT / ".lake", prefix="locality-") as folder:
        test(Path(folder), mathlib_path(mathlib), proof)
