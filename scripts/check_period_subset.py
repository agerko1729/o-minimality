"""Reconstruct the December 21 period audit. Only --replay runs Lean."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile

from . import check_extensions as checks

ENTRY = "ReviewPeriodSubset"
ROOTS = Path("docs/period-review-imports.txt")
SOURCES = Path("papers/sharp-periods/formal")
# One-based lines in the pinned manifest, all with named closed types.
OMITTED = {818, 819, 820, 827, 828, 829, 830, 831, 833, 834,
           837, 839, 840, 842, 843, 844, 845, 846, 847}

MANIFEST_SHA = "9509eb96a33093d47edee2f0fa484f6083c0984cbd5d2a27675eb1f402721ac8"
SUBSET_SHA = "3873f34e396090425c43076ecdc1766699de415db2e13ed6443d0cfa79ff58ab"
LOADER_SHA = "a9905b4177e980ad6b2250e6033032f96400e0b0852ace98d29435ba20acb084"
SOURCES_SHA = "76600ab2cda197e63285e52774d81d976364404062f7c58976c2733e8af42670"
EXPORT_SHA = "8cbd65a36c2d12f6f0eee6ab3958fb10db09a3372e21abf32b7d9f6f3d379506"


def digest(text):
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def require(text, expected, description):
    if digest(text) != expected:
        raise SystemExit(f"Mismatch with the period review: {description}")


def select_targets(manifest):
    require(manifest, MANIFEST_SHA, "original targets")
    selected = "".join(line + "\n" for i, line in enumerate(manifest.splitlines(), 1)
                       if i not in OMITTED)
    require(selected, SUBSET_SHA, "selected targets")
    return selected


def load_sources(roots):
    loader = "module\n" + "".join(f"public import {name}\n" for name in roots)
    require(loader, LOADER_SHA, "import list")
    # Sufficient for these pinned modules. Verify the resulting inventory
    # independently, including every source digest, with LF line endings.
    imports = re.compile(r"^(?:public |private |meta |public meta )?import (?:all )?([\w.]+)",
                         re.MULTILINE)
    files = {}
    pending = list(roots)
    while pending:
        name = pending.pop()
        path = SOURCES / Path(*name.split(".")).with_suffix(".lean")
        if name in files or not path.is_file():
            continue
        files[name] = path.read_text(encoding="utf-8")
        pending.extend(imports.findall(files[name]))
    inventory = "".join(f"{name} {digest(files[name])}\n" for name in sorted(files))
    require(inventory, SOURCES_SHA, "supplementary sources")
    return loader, files


def prepare(dest):
    selected = select_targets((SOURCES / "targets.txt").read_text(encoding="utf-8"))
    loader, files = load_sources(ROOTS.read_text(encoding="utf-8").splitlines())
    (dest / f"{ENTRY}.lean").write_bytes(loader.encode())
    targets = dest / "targets.txt"
    targets.write_bytes(selected.encode())
    names = checks.read_targets(targets)
    print(f"{len(files)} modules, {len(names)} targets, "
          f"{sum(p is not None for p in names.values())} pinned types", flush=True)
    return files, targets, names


def expand_groups(files, names):
    """Check the individual types behind the two geometric groups in this export."""
    expanded = names.copy()
    for group in ("Arithmetic", "Bundles"):
        source = files["PeriodGeometricResults." + group]
        for name in re.findall(r"([\w.]+)\.verified\b", source):
            stem = "SharpPeriods." + name
            key, expected = stem + ".verified", stem + ".Claims"
            if expanded.get(key) not in (None, expected):
                raise SystemExit(f"Inconsistent type for {key}")
            expanded[key] = expected
    return expanded


def replay(dest, files, targets, names):
    inventory = dest / "inventory"
    for name, content in files.items():
        path = inventory / Path(*name.split(".")).with_suffix(".lean")
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(content.encode())
    config = Path("lakefile.toml").read_text(encoding="utf-8")
    config += checks.flat("Supplement", SOURCES)
    config += checks.library("PeriodReview", dest, [ENTRY])
    cfg = dest / "review.toml"
    cfg.write_text(config, encoding="utf-8")
    lake = ["lake", "-f", str(cfg)]
    subprocess.run([*lake, "build", "+" + ENTRY], check=True)
    env = [*lake, "env"]
    subprocess.run([*env, "lean", "--run", "scripts/AuditAdditions.lean",
                    ENTRY, inventory, targets], check=True)
    export = checks.CACHE / "period-subset.ndjson"
    checks.export_targets(env, ENTRY, names, export)
    before = checks.export_digest(export)
    expanded = expand_groups(files, names)
    checks.check_export(export, expanded)
    print(f"{len(expanded)} exported theorem bodies, "
          f"{sum(p is not None for p in expanded.values())} literal closed types", flush=True)
    subprocess.run([*env, "leanchecker", "--from-export", export], check=True)
    subprocess.run([*env, "lean4lean", "--import", export], check=True)
    if before != checks.export_digest(export):
        raise SystemExit("Proof bytes changed during replay")
    print(f"{before}  {export}")
    if before != EXPORT_SHA:
        raise SystemExit("Both checkers accepted different bytes from the recorded export.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", action="store_true",
                        help="Build, export and run Lean and Lean4Lean. Requires several GB.")
    args = parser.parse_args()
    os.chdir(checks.ROOT)
    checks.CACHE.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=checks.CACHE) as tmp:
        dest = Path(tmp).resolve().relative_to(checks.ROOT)
        plan = prepare(dest)
        if args.replay:
            replay(dest, *plan)
