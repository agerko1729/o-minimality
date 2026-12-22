"""Small positive and negative controls for the offline comparison tools."""
from __future__ import annotations

import contextlib
import io
import json
import os
from pathlib import Path
import subprocess
import tempfile

from build_local import ROOT, FLAGS
from compare_statements import PRIMITIVES
from inspect_export import inspect
from replay import configure_tools


def produce(root: Path, module: str, code: str, goals: list[str]) -> Path:
    src = root / (module + ".lean")
    data = root / (module + ".ndjson")
    src.write_text(code, encoding="utf-8")
    env = {**os.environ, "LEAN_PATH": str(root)}
    subprocess.run(["lean", *FLAGS, "-o", module + ".olean", src.name],
                   check=True, env=env, cwd=root)
    with data.open("wb") as stream:
        subprocess.run(["leanexport", module, "--", *goals], check=True,
                       stdout=stream, env=env, cwd=root)
    return data


def check(root: Path, challenge: Path, proof: Path, succeeded: bool,
          message: str) -> None:
    result = subprocess.run(["lean", *FLAGS, "--run", "CheckExport.lean",
                             str(challenge), str(proof), str(root / "pairs.json"),
                             str(root / "targets.txt")],
                            text=True, capture_output=True, encoding="utf-8")
    output = (result.stdout + result.stderr).strip()
    if (result.returncode == 0) != succeeded or message not in output:
        raise RuntimeError(f"Unexpected comparison result {result.returncode}: {output}")
    print(output)


def controls(root: Path) -> None:
    pairs = {"Control.answer": "Control.Question"}
    (root / "pairs.json").write_text(json.dumps(pairs), encoding="utf-8")
    (root / "targets.txt").write_text("Control.answer\n", encoding="utf-8")
    statement = "def Control.Question : Prop := True ∨ False\n"
    block = ["Control.Question", *PRIMITIVES]
    right = produce(root, "Expected", statement, block)
    other = produce(root, "Different", "def Control.Question : Prop := False\n", block)
    good = produce(root, "Good", statement +
                   "theorem Control.answer : Control.Question := Or.inl True.intro\n",
                   [*block, *pairs])
    wrong_type = produce(root, "WrongType", statement +
                         "theorem Control.answer : True := True.intro\n", [*block, *pairs])
    extra_axiom = produce(root, "ExtraAxiom", statement +
                          "axiom Control.premise : Control.Question\n"
                          "theorem Control.answer : Control.Question := Control.premise\n",
                          [*block, *pairs])
    if not good.read_bytes().startswith(right.read_bytes()):
        raise RuntimeError("Expected definition prefix differs")
    if good.read_bytes().startswith(other.read_bytes()):
        raise RuntimeError("Did not notice a changed definition")
    check(root, right, good, True, "Lake comparison passed")
    check(root, other, good, False, "Const does not match")
    check(root, right, wrong_type, False, "does not have literal type")
    check(root, right, extra_axiom, False, "Prohibited axiom declaration Control.premise")
    with contextlib.redirect_stdout(io.StringIO()):
        inspect(good, list(pairs), pairs)
        for data, message in [(wrong_type, "Wrong theorem type"), (extra_axiom, "Unexpected axiom")]:
            try:
                inspect(data, list(pairs), pairs)
            except ValueError as exc:
                if message not in str(exc):
                    raise
            else:
                raise RuntimeError(f"Did not reject {data}")
    print("Both methods accepted the match and rejected the changed definition, changed type and added axiom.")


if __name__ == "__main__":
    os.chdir(ROOT)
    configure_tools()
    os.environ.pop("LEAN_PATH", None)
    (ROOT / ".lake").mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=ROOT / ".lake", prefix="control-") as directory:
        controls(Path(directory))
