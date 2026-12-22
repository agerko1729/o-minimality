"""Check the exact theorem names and axiom declarations in a Lean 4 export."""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path

ALLOWED = frozenset(("propext", "Classical.choice", "Quot.sound"))
EXCLUDED = {
    tuple(s.split(".")) for s in (
        "Hilbert16.theoremA", "Hilbert16.H_finite", "Hilbert16.ODE.uniform",
        "DulacOmin.Returns.cycle_bound", "DulacOmin.Returns.degree_bound",
    )
}


def inspect(path: Path, targets: list[str], pairs: dict[str,str] | None = None) -> str:
    expect = {tuple(n.split(".")) for n in targets}
    if not expect or len(expect) != len(targets):
        raise ValueError("The target list must be nonempty and contain no duplicates")
    allowed = {tuple(n.split(".")) for n in ALLOWED}
    found = set()
    axioms = set()
    names: dict[int, tuple[str | int, ...]] = {0: ()}
    checks = {tuple(t.split(".")):tuple(s.split(".")) for t,s in (pairs or {}).items()}
    if set(checks).difference(expect):
        raise ValueError("Missing proof in requested theorems")
    statements = set(checks.values())
    declared = set()
    expressions = {}
    h = hashlib.sha256()
    theorems = 0
    with path.open("rb") as stream:
        meta = stream.readline()
        h.update(meta)
        header = json.loads(meta)["meta"]
        if (header["format"]["version"] != "3.1.0"
                or header["lean"]["githash"] != "eb6cafb7290e8bd5f2937522d8d804f58f02bafc"):
            raise ValueError("The audit expects the pinned Lean toolchain and NDJSON format 3.1.0")
        print(meta.decode().rstrip(), flush=True)
        for line in stream:
            h.update(line)
            if line.startswith(b'{"in":'):
                obj = json.loads(line)
                if obj["in"] in names:
                    raise ValueError("Duplicate name identifier")
                if "str" in obj:
                    entry = obj["str"]
                    piece = entry["str"]
                else:
                    entry = obj["num"]
                    piece = entry["i"]
                names[obj["in"]] = (*names[entry["pre"]], piece)
            elif checks and line.startswith(b'{"def":'):
                obj = json.loads(line)["def"]
                name = names[obj["name"]]
                if name in statements:
                    if name in declared or obj["levelParams"] or obj["safety"] != "safe":
                        raise ValueError(f"Unexpected definition {name}")
                    declared.add(name)
            elif checks and line.startswith(b'{"const":'):
                obj = json.loads(line)
                name = names[obj["const"]["name"]]
                if name in statements and not obj["const"]["us"]:
                    expressions[obj["ie"]] = name
            elif line.startswith(b'{"thm":'):
                theorems += 1
                obj = json.loads(line)["thm"]
                name = names[obj["name"]]
                if name in EXCLUDED:
                    raise ValueError(f"Found an excluded limit-cycle bound: {name}")
                if name in expect:
                    if name in found:
                        raise ValueError(f"Duplicate declaration {name}")
                    found.add(name)
                if name in checks:
                    target = checks[name]
                    if obj["levelParams"] or target not in declared or expressions.get(obj["type"]) != target:
                        raise ValueError(f"Wrong theorem type for {name}")
                    print(f"Verified literal type {'.'.join(name)} : {'.'.join(target)}",flush=True)
            elif line.startswith(b'{"axiom":'):
                name = names[json.loads(line)["axiom"]["name"]]
                if name not in allowed:
                    raise ValueError(f"Unexpected axiom {name}")
                axioms.add(name)
            elif b'"axiom":' in line or b'"thm":' in line or b'"in":' in line:
                raise ValueError("Unexpected declaration format")
    if found != expect:
        raise ValueError(f"Missing theorem declarations {expect - found}")
    print(f"Found all {len(found)} requested theorems out of {theorems} theorem declarations")
    print("Axiom declarations " + ", ".join(sorted(".".join(a) for a in axioms)))
    digest = h.hexdigest()
    print(f"{path.stat().st_size} bytes, SHA-256 {digest}", flush=True)
    return digest


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("export", type=Path)
    ap.add_argument("targets", type=Path)
    ap.add_argument("--pairs", type=Path)
    ns = ap.parse_args()
    inspect(ns.export, ns.targets.read_text(encoding="utf-8").split(),
            json.loads(ns.pairs.read_text(encoding="utf-8")) if ns.pairs else None)
