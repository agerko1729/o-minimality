"""Export a list of theorems, then check the bytes without importing any .olean."""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import shutil
import re
import subprocess
import sys
import time

from build_local import ROOT, dependencies
from inspect_export import inspect
from compare_statements import compare, block_targets, compare_with_lake, core_lists

SWITCHES = {
    "leanchecker": ["--from-export"],
    "lean4lean": ["--import"],
    "con-ron": ["--verified", "--jobs=2"],
    "nanoda_bin": [],
    "leanchecker-paranoid": ["--from-export"],
    "con-leche": [],
}


def configure_tools() -> None:
    """Use the tools bundled with the pinned Lean compiler, even with elan."""
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    if "eb6cafb7290e8bd5f2937522d8d804f58f02bafc" not in version:
        raise ValueError(f"Expected Lean 4.35.0, found {version}")
    prefix = subprocess.check_output(["lean", "--print-prefix"], text=True).strip()
    os.environ["PATH"] = str(Path(prefix) / "bin") + os.pathsep + os.environ["PATH"]
    os.environ["LEAN_ABORT_ON_PANIC"] = "1"
    print(version, flush=True)


def run(args: list[str], log: Path) -> None:
    started = time.monotonic()
    print(f"Checking with {args[0]}", flush=True)
    with log.open("wb") as stream:
        result = subprocess.run(args, stdout=stream, stderr=subprocess.STDOUT)
    with log.open("r", encoding="utf-8", errors="replace") as stream:
        lines = stream.read().splitlines()
    for line in lines[-2:]:
        print(line, flush=True)
    print(f"Exit {result.returncode}, {time.monotonic()-started:.1f} s", flush=True)
    result.check_returncode()


def check_file(p: Path, names: list[str], out: Path, label: str) -> None:
    for name in names:
        if not shutil.which(name):
            raise FileNotFoundError(f"{name} is missing from PATH")
        arg = p
        if name == "nanoda_bin":
            arg = out / (label + "-nanoda.json")
            arg.write_text(json.dumps({
                "use_stdin": False, "export_file_path": str(p),
                "permitted_axioms": ["Classical.choice", "Quot.sound", "propext"],
                "unpermitted_axiom_hard_error": True, "num_threads": 2,
                "nat_extension": True, "string_extension": True,
            }, indent=2)+"\n", encoding="utf-8")
        run([name,*SWITCHES[name],str(arg)], out / (label+"-"+name+".log"))


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--module", default="Speissegger")
    ap.add_argument("--targets", type=Path, default=Path("final-targets.txt"))
    ap.add_argument("--label", default="full", help="base name of the export and log files")
    ap.add_argument("--reuse", action="store_true", help="replay an existing export")
    ap.add_argument("--no-lake", action="store_true", help="use the provided LEAN_PATH")
    ap.add_argument("--dulac", type=Path, help="use the same prebuilt checkout as build_local.py")
    ap.add_argument("--build-label", default="fresh", help="the build_local.py output label")
    ap.add_argument("--pairs", type=Path, help="closed pairs (default: final-pairs.json with final-targets.txt)")
    ap.add_argument("--two-conjectures", action="store_true",
                    help="export just the two 2022 assertions through Speissegger.TwoProofs")
    ap.add_argument("--all-checkers", action="store_true", help="use all six bundled modes")
    ap.add_argument("--checkers", nargs="+", choices=SWITCHES,
                    default=["leanchecker","lean4lean","con-ron"])
    args = ap.parse_args()
    if not re.fullmatch(r"[a-z][a-z0-9-]*", args.label):
        raise ValueError("Invalid export name")
    if args.dulac:
        root = args.dulac.resolve()
        if not re.fullmatch(r"[a-z][a-z0-9-]*", args.build_label):
            raise ValueError("Invalid build label")
        paths = [*dependencies(root), ROOT / ".lake" / args.build_label / "lib" / "lean"]
        os.environ["LEAN_PATH"] = os.pathsep.join(map(str, paths))
        args.no_lake = True
    if args.all_checkers:
        args.checkers = list(SWITCHES)
    if not args.pairs and args.targets.name == "final-targets.txt":
        args.pairs = Path("final-pairs.json")
    os.chdir(ROOT)
    configure_tools()
    out = Path(".lake") / "checks"
    out.mkdir(parents=True,exist_ok=True)
    if args.two_conjectures:
        args.module = "Speissegger.TwoProofs"
        args.pairs, args.targets = core_lists(out)
        if args.label == "full":
            args.label = "course"
    p = out / (args.label+".ndjson")
    targets = args.targets.read_text(encoding="utf-8").split()
    if not targets or len(set(targets)) != len(targets):
        raise ValueError("The target list must be nonempty and contain no duplicates")
    pairs = json.loads(args.pairs.read_text(encoding="utf-8")) if args.pairs else {}
    if set(pairs).difference(targets) or (args.pairs and not pairs):
        raise ValueError("Check the mapping of statement names to proof names")
    statements = list(dict.fromkeys(pairs.values()))
    if not args.reuse:
        command = ([] if args.no_lake else ["lake","env"]) + [
            "leanexport",args.module,"--",*block_targets(statements),*targets]
        print(f"Exporting {len(targets)} theorems from {args.module}", flush=True)
        partial = p.with_suffix(".partial")
        with partial.open("wb") as f:
            subprocess.run(command,stdout=f,check=True)
        partial.replace(p)
    inspect(p, targets, pairs)
    if pairs:
        isolated = compare(p, statements, not args.no_lake)
        compare_with_lake(isolated, p, args.pairs, args.targets)
    os.environ.pop("LEAN_PATH", None)
    check_file(p, args.checkers, out, args.label)
    print("All requested checks passed.", flush=True)


if __name__ == "__main__":
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    main()
