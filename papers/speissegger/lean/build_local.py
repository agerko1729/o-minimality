"""Rebuild the project in isolation, using existing pinned dependency caches.

The normal entry point is 'lake build'. This is an offline alternative for
systems with an existing, built dulac-o-minimality checkout. It runs Lean
directly, without writing into that checkout or relying on old project objects.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import subprocess
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent
FLAGS = ["-DautoImplicit=false", "-DwarningAsError=true"]
SIDECARS = (".olean", ".olean.private", ".olean.server", ".ir", ".ir.sig")


def digest(p: Path) -> str:
    with p.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def dependencies(dulac: Path) -> list[Path]:
    packages = json.loads((ROOT/"lake-manifest.json").read_text(encoding="utf-8"))["packages"]
    result = []
    for package in reversed(packages):
        name = package["name"]
        directory = dulac if name == "dulac_ominimality" else dulac/".lake"/"packages"/name
        cmd = ["git", "-C", str(directory)]
        rev = subprocess.check_output([*cmd, "rev-parse", "HEAD"]).decode().strip()
        if rev != package["rev"]:
            raise ValueError(f"Unexpected revision of {name} at {directory}")
        if subprocess.check_output([*cmd, "status", "--porcelain=v1", "-uno"]).strip():
            raise ValueError(f"Modified tracked files in {directory}")
        print(name, rev, flush=True)
        result.append(directory/".lake"/"build"/"lib"/"lean")
    return result


def plan(targets: list[str]) -> dict[str, tuple[Path,list[str]]]:
    modules = {}
    visiting = set()

    def add(name: str) -> None:
        if name in modules:
            return
        if name in visiting:
            raise ValueError(f"Import cycle at {name}")
        if not re.fullmatch(r"Speissegger(?:\.[A-Za-z0-9_]+)*", name):
            raise ValueError(f"Not a project module: {name}")
        visiting.add(name)
        path = Path(name.replace(".", "/") + ".lean")
        imports = []
        for line in (ROOT/path).read_text(encoding="utf-8").splitlines():
            if re.match(r"^(?:(?:public|meta) )*import ", line):
                imports.extend(tok for tok in line.split() if tok.startswith("Speissegger."))
        for i in imports:
            add(i)
        modules[name] = (path, imports)
        visiting.remove(name)

    for name in targets:
        add(name)
    return modules


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--dulac", required=True, type=Path, help="pinned prebuilt checkout")
    ap.add_argument("--label", default="fresh", help="directory under .lake")
    ap.add_argument("--resume", action="store_true", help="reuse matching build records")
    ap.add_argument("--targets", nargs="+", default=["Speissegger"])
    ap.add_argument("--audit", nargs="*", default=[])
    ns = ap.parse_args()
    if not re.fullmatch(r"[a-z][a-z0-9-]*", ns.label) or ns.label in {"packages","build","checks"}:
        raise ValueError("Choose a dedicated build directory name")
    dulac = ns.dulac.resolve()
    os.chdir(ROOT)
    version = subprocess.check_output(["lean", "--version"]).decode().strip()
    if "4.35.0" not in version or "eb6cafb7290e8bd5f2937522d8d804f58f02bafc" not in version:
        raise ValueError(f"Unexpected Lean version {version}")
    print(version, flush=True)
    prefix = ROOT / ".lake" / ns.label
    out = prefix / "lib" / "lean"
    index = prefix / "build-records.json"
    paths = [*dependencies(dulac), out]
    env = {**os.environ, "LEAN_PATH": os.pathsep.join(map(str, paths))}
    env.setdefault("LEAN_NUM_THREADS", "3")
    plan_ = plan(ns.targets)
    if prefix.exists() and not (ns.resume and index.exists()):
        raise FileExistsError(f"{prefix} exists, choose a new label or --resume")
    out.mkdir(exist_ok=True, parents=True)
    session = [version, digest(ROOT/"lake-manifest.json"), FLAGS]
    if ns.resume and index.is_file():
        records = json.loads(index.read_text(encoding="utf-8"))
        if records["session"] != session:
            raise ValueError("Changed toolchain, manifest or flags")
    else:
        records = {"session": session, "modules": {}}
    modules = records["modules"]
    def save() -> None:
        temp = index.with_suffix(".tmp")
        temp.write_text(json.dumps(records, indent=2)+"\n", encoding="utf-8")
        temp.replace(index)
    save()
    t0 = time.monotonic()
    built = reused = 0
    print(f"Checking {len(plan_)} local modules in {out}", flush=True)
    for i, (name, (src, deps)) in enumerate(plan_.items(),1):
        obj = (out / src).with_suffix(".olean")
        obj.parent.mkdir(exist_ok=True, parents=True)
        sha = digest(src)
        key = hashlib.sha256(json.dumps([sha,*[modules[n]["key"] for n in deps]]).encode()).hexdigest()
        def output_hashes() -> dict[str,str]:
            return {s:digest(obj.with_suffix(s)) for s in SIDECARS if obj.with_suffix(s).is_file()}
        m = modules.get(name)
        if (m and m["key"] == key and obj.is_file() and output_hashes() == m["products"]):
            reused += 1
            continue
        print(f"{i}/{len(plan_)} {name}", flush=True)
        subprocess.run(["lean",*FLAGS,"-o",str(obj),str(src)],check=True,env=env)
        if digest(src) != sha:
            raise RuntimeError(f"Changed while compiling {src}")
        modules[name] = {"sha256":sha,"key":key,"products":output_hashes()}
        built += 1
        save()
    for name, (src, _) in plan_.items():
        if digest(src) != modules[name]["sha256"]:
            raise RuntimeError(f"Changed since compilation {src}, rerun with --resume")
    print(f"Built {built}, verified {reused} existing objects, {time.monotonic()-t0:.1f} s",flush=True)
    for f in ns.audit:
        print(f"Checking {f}",flush=True)
        subprocess.run(["lean",*FLAGS,f],env=env,check=True)


if __name__ == "__main__":
    main()
