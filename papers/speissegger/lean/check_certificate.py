"""Check the compact proof distribution without building the research projects."""
from __future__ import annotations

import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

from build_local import ROOT, digest
from compare_statements import compare, compare_with_lake, core_lists, CORE_TYPE
from inspect_export import inspect
from replay import SWITCHES, check_file, configure_tools


def mathlib_path(root: Path) -> str:
    """Accept a built Mathlib project or a Mathlib dependency in a Lake project."""
    manifest = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
    paths = []
    for p in reversed(manifest["packages"]):
        if p["name"] in ("hilbert16", "jordan_pick", "dulac_ominimality"):
            continue
        if p["name"] == "mathlib":
            options = [root]
        else:
            options = [root / ".lake" / "packages" / p["name"], root.parent / p["name"]]
        for folder in options:
            if not (folder / ".git").exists():
                continue
            cmd = ["git", "-C", str(folder)]
            rev = subprocess.check_output([*cmd, "rev-parse", "HEAD"], text=True).strip()
            if rev != p["rev"]:
                continue
            if subprocess.check_output([*cmd, "status", "--porcelain=v1", "-uno"]).strip():
                raise ValueError(f"Modified tracked files in {folder}")
            paths.append(str(folder / ".lake" / "build" / "lib" / "lean"))
            print(p["name"], rev, flush=True)
            break
        else:
            raise ValueError(f"Missing pinned checkout of {p['name']} in {options}")
    return os.pathsep.join(paths)


def unpack(certificate: Path, dest: Path, record: dict) -> None:
    if digest(certificate) != record["gzip_sha256"]:
        raise ValueError("Compressed file does not match the accompanying record")
    if dest.is_file():
        if digest(dest) != record["export_sha256"]:
            raise ValueError(f"Existing file {dest} has unexpected contents")
        return
    partial = dest.with_suffix(".partial")
    h = hashlib.sha256()
    size = 0
    with gzip.open(certificate, "rb") as src, partial.open("wb") as f:
        while data := src.read(1 << 20):
            size += len(data)
            if size > record["export_bytes"]:
                raise ValueError("Oversize proof export")
            h.update(data)
            f.write(data)
    if size != record["export_bytes"] or h.hexdigest() != record["export_sha256"]:
        raise ValueError("Uncompressed bytes differ from the recorded export")
    partial.replace(dest)


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("file", type=Path, help="the separate .ndjson.gz proof file")
    ap.add_argument("--mathlib", type=Path, help="also compare source statements using built Mathlib")
    ap.add_argument("--two-conjectures", action="store_true",
                    help="with --mathlib, independently compile only the one-file 2022 statement")
    ap.add_argument("--all-checkers", action="store_true", help="use all six bundled modes")
    ap.add_argument("--checkers", choices=SWITCHES, nargs="+", default=["con-ron", "leanchecker"])
    a = ap.parse_args()
    if a.two_conjectures and not a.mathlib:
        ap.error("--two-conjectures requires --mathlib")
    src = a.file.resolve()
    ml = a.mathlib.resolve() if a.mathlib else None
    os.chdir(ROOT)
    configure_tools()
    receipt = ROOT.parent / "checks" / "certificate.json"
    record = json.loads(receipt.read_text(encoding="utf-8"))
    out = Path(".lake") / "checks"
    out.mkdir(parents=True, exist_ok=True)
    path = out / "certificate.ndjson"
    print("Checking the compressed and uncompressed file hashes", flush=True)
    unpack(src, path, record)
    names = (ROOT / "final-targets.txt").read_text(encoding="utf-8").split()
    pairs = json.loads((ROOT / "final-pairs.json").read_text(encoding="utf-8"))
    if inspect(path, names, pairs) != record["export_sha256"]:
        raise ValueError("The export changed during inspection")
    with path.open("rb") as f:
        header = f.read(record["statement_bytes"])
    if hashlib.sha256(header).hexdigest() != record["statement_sha256"]:
        raise ValueError("Unexpected statement prefix")
    del header
    if ml is not None:
        os.environ["LEAN_PATH"] = mathlib_path(ml)
        if a.two_conjectures:
            isolated = compare(path, [CORE_TYPE], False)
            compare_with_lake(isolated, path, *core_lists(out))
        else:
            isolated = compare(path, list(dict.fromkeys(pairs.values())), False)
            compare_with_lake(isolated, path, Path("final-pairs.json"), Path("final-targets.txt"))
    else:
        print("Checked the recorded statement hash. To rebuild the statements pass --mathlib.",flush=True)
    os.environ.pop("LEAN_PATH", None)
    check_file(path, list(SWITCHES) if a.all_checkers else a.checkers, out, "certificate")
    print("All requested checks passed.", flush=True)


if __name__ == "__main__":
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    main()
