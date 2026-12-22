"""Compare an independently rebuilt Mathlib-only statement export with the proof.

List the statement definitions before the requested theorems in leanexport.
The resulting byte prefix should be identical to the export of the definitions
in isolation. See inspect_export.py for the separate check of theorem types.
"""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

from build_local import FLAGS, ROOT, plan

# The primitive targets in Lake.CLI.Check, Lean 4.35.0, together
# with the standard axioms and the four primitive quotient constants.
# Compare these even if no statement explicitly mentions them.
PRIMITIVES = """
Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble
Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList
Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam
semiOutParam outParam propext Classical.choice Quot.sound Quot Quot.mk
Quot.lift Quot.ind
""".split()

CORE_THEOREM = "Speissegger.two_conjectures"
CORE_TYPE = "Speissegger.Plain.TwoConjectures"


def core_lists(directory: Path) -> tuple[Path, Path]:
    """The only pair needed to check the self-contained 2022 statement."""
    pairs = directory / "2022-pairs.json"
    targets = directory / "2022-targets.txt"
    pairs.write_text(json.dumps({CORE_THEOREM: CORE_TYPE}) + "\n", encoding="utf-8")
    targets.write_text(CORE_THEOREM + "\n", encoding="utf-8")
    return pairs, targets


def block_targets(statements: list[str]) -> list[str]:
    if CORE_TYPE in statements:
        # An export of the one-file statement and all primitives is itself
        # an exact prefix of the full statement block and the full solution.
        return [CORE_TYPE, *PRIMITIVES, *(s for s in statements if s != CORE_TYPE)]
    return [*statements, *PRIMITIVES] if statements else []


def standalone(use_lake: bool, module: str) -> dict[str, str]:
    env = dict(os.environ)
    if use_lake:
        env["LEAN_PATH"] = json.loads(subprocess.check_output([
            "lake", "env", sys.executable, "-c", "import json,os; print(json.dumps(os.environ['LEAN_PATH']))"
        ]))
    # Eliminate research project search paths. Only Lean, Mathlib and its
    # utilities are needed to elaborate the statements.
    paths = [Path(p).resolve() for p in env["LEAN_PATH"].split(os.pathsep) if p]
    paths = [p for p in paths if not any((p/n).exists()
             for n in ("Speissegger", "DulacOmin", "Hilbert16", "Dulac", "JordanPick", "Wilkie"))]
    dest = ROOT/".lake"/"isolated"/"lib"/"lean"
    dest.mkdir(parents=True, exist_ok=True)
    env["LEAN_PATH"] = os.pathsep.join(map(str, [dest, *paths]))
    modules = plan([module])
    for name,(src,_) in modules.items():
        for line in src.read_text(encoding="utf-8").splitlines():
            match = re.match(r"^(?:(?:public|meta) )*import (.+)", line)
            if match and any(not(n in modules or n.startswith("Mathlib.")) for n in match[1].split()):
                raise ValueError(f"Unexpected statement dependency in {name}: {line}")
        out = dest/src.with_suffix(".olean")
        out.parent.mkdir(exist_ok=True, parents=True)
        print(f"Rebuilding {name} without the research dependencies",flush=True)
        subprocess.run(["lean", *FLAGS, "-o", str(out), str(src)], env=env, check=True)
    return env


def compare(path: Path, statements: list[str], use_lake: bool) -> Path:
    solo = statements == [CORE_TYPE]
    module = "Speissegger.TwoConjectures" if solo else "Speissegger.Challenges"
    env = standalone(use_lake, module)
    cmd = ["leanexport", module, "--", *block_targets(statements)]
    h = hashlib.sha256()
    size = 0
    independent = path.with_name(path.stem + ("-2022.ndjson" if solo else "-statements.ndjson"))
    partial = independent.with_suffix(".partial")
    with (path.open("rb") as f, partial.open("wb") as out,
          subprocess.Popen(cmd, env=env, stdout=subprocess.PIPE) as proc):
        assert proc.stdout is not None
        while block := proc.stdout.read(1024*1024):
            if f.read(len(block)) != block:
                proc.kill()
                raise ValueError(f"Different statement exports at block starting at byte {size}")
            out.write(block)
            h.update(block)
            size += len(block)
        status = proc.wait()
        if status or size < 1024:
            raise ValueError(f"Statement export failed with exit {status} and {size} bytes")
    partial.replace(independent)
    print(f"{len(statements)} statement definitions and all their dependencies are byte-identical",flush=True)
    print("This comparison includes Lake's primitive targets and the standard axioms",flush=True)
    print(f"Prefix {size} bytes, SHA-256 {h.hexdigest()}",flush=True)
    return independent


def compare_with_lake(independent: Path, proof: Path, pairs: Path, names: Path) -> None:
    """Use Lake's own comparison code with no definition holes or placeholder proofs."""
    env = dict(os.environ)
    env.pop("LEAN_PATH", None)
    print("Comparing the two exports with Lake.Check.compareAt and Lake.Check.checkAxioms",
          flush=True)
    subprocess.run(["lean", *FLAGS, "--run", "CheckExport.lean",
                    str(independent),str(proof),str(pairs),str(names)], check=True, env=env)
