"""Build and audit the additional Lean results. Run with Python 3.11 or later."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
CACHE = Path(".lake")
ALLOWED_AXIOMS = ("propext", "Classical.choice", "Quot.sound")
SPEISSEGGER_SHA = "25651a1e1de1d5f90e4c414c114883da68eda1642846e8b1b6352adf052b6971"
ENTRIES = {
    "speissegger": "Extensions",
    "kneser": "KneserComparison",
    "periods": "SharpPeriods",
    "sharp-periods": "PeriodResults",
    "sharp-ln": "PfaffianCharge",
    "pfaffian": "SharpPfaffian",
}

# Separate entry points and streams preserve the historical release digests.
REVIEW_ENTRIES = {
    "review-dulac": "DisconnectedReturn",
    "review-speissegger": "AnalyticWindow",
    "review-kneser": "Simultaneous",
    "review-sharp-ln": "MixedRows",
    "review-sharp-periods": "ScopeCheck",
}

CURRENT = "2026-12-22-r3"
RECEIPTS = ROOT / "docs" / "receipts"
EXAMPLE = "example-periods"
COMPACT = "compact-speissegger"
CYCLICITY = "cyclicity-speissegger"
ORIENTATION = "orientation-speissegger"
LINES = "lines-speissegger"
SPHERE_SUPPLEMENTS = {
    COMPACT: ("compact", "CompactFamily", "CompactProof"),
    CYCLICITY: ("cyclicity", "LocalCyclicity", "CyclicityProof"),
    ORIENTATION: ("orientation", "Orientation", "OrientationProof"),
    LINES: ("analytic-lines", "AnalyticLines", "LineProof"),
}
GROUPS = {**ENTRIES, **REVIEW_ENTRIES, EXAMPLE: "MarkedLogExample",
          **{g: entry for g, (_, _, entry) in SPHERE_SUPPLEMENTS.items()}}


def groups_for(name):
    if name in ("original-supplements", "all"):
        return list(ENTRIES)
    if name == "reviews":
        return list(REVIEW_ENTRIES)
    return [name]


def target_file(group):
    if group in SPHERE_SUPPLEMENTS:
        folder = SPHERE_SUPPLEMENTS[group][0]
        return Path("papers/speissegger") / folder / "targets.txt"
    if group == EXAMPLE:
        return Path("papers/sharp-periods/examples/targets.txt")
    if group in ("periods", "pfaffian"):
        return Path("docs") / ("period-targets.txt" if group == "periods" else "pfaffian-targets.txt")
    folder = "checks" if group in REVIEW_ENTRIES else "formal"
    return Path("papers") / group.removeprefix("review-") / folder / "targets.txt"


def expected_exports(revision, groups):
    result = {}
    for line in (RECEIPTS / revision / "exports.sha256").read_text(encoding="ascii").splitlines():
        match = re.fullmatch(r"([a-f0-9]{64})  \.lake/([\w-]+)\.ndjson", line)
        if not match or match[2] in result:
            raise SystemExit(f"Invalid release receipt in {revision}")
        result[match[2]] = match[1]
    for group in groups:
        if group not in result:
            raise SystemExit(f"No export recorded for {group} in {revision}")
    return result


def show_plan(groups, baseline, hashes):
    for group in groups:
        path = target_file(group)
        targets = read_targets(path)
        pinned = sum(typ is not None for typ in targets.values())
        print(f"{group} -> {module(group)} ({len(targets)} targets, {pinned} named types)  {path.as_posix()}")
        if baseline:
            print(f"  Expected SHA-256 at {baseline}  {hashes[group]}")
    omitted = sorted(GROUPS.keys() - set(groups))
    print("Omitted groups:", ", ".join(omitted) or "none")
    print("Separate checks omitted: root Audit.lean, SharpLNAudit.lean, Kneser standalone, "
          "correspondence standalone and period subset. See docs/Claims.md.")


def module(group):
    return GROUPS[group]


def check_sources(directory, files):
    """Never silently reuse an edited archive extraction."""
    for name, content in files.items():
        path = directory / name
        if not path.is_file() or path.read_bytes() != content:
            raise SystemExit(f"Source mismatch at {path}. Restore the pinned sources.")


def speissegger(anc):
    paper = anc.parent
    subprocess.run([sys.executable, paper / "checks/check_package.py"], check=True)
    return paper / "lean"


def library(name, src, roots, strict=True):
    # Ancillary files have flat module names. Give Lake their exact roots.
    flags = "leanOptions = { autoImplicit = false, warningAsError = true }\n" if strict else ""
    return (f'\n[[lean_lib]]\nname = "{name}"\nsrcDir = "{src.as_posix()}"\n'
            f"roots = {json.dumps(roots)}\n{flags}")


def flat(name, src):
    # PeriodLanguage is already registered in the root configuration.
    roots = {p.stem for p in src.glob("*.lean")} - {"PeriodLanguage"}
    return library(name, src, sorted(roots))


def setup(group):
    targets = target_file(group)
    if group == "pfaffian":
        return ["lake"], Path("SharpPfaffian"), targets
    if group == "periods":
        return ["lake"], Path("SharpPeriods"), targets
    paper = targets.parents[1]
    src = paper / "formal"
    config = Path("lakefile.toml").read_text(encoding="utf-8")
    if group == "speissegger" or group in SPHERE_SUPPLEMENTS:
        anc = paper / "anc"
        config += library("Speissegger", speissegger(anc), ["Speissegger"])
        config += flat("Ancillary", anc)
        if group in SPHERE_SUPPLEMENTS:
            src = targets.parent
            # Make the required flat modules visible without building any
            # other target. Local cyclicity uses CompactGraph. Orientation
            # imports only SignedQuestion from the local group.
            deps = {COMPACT: (), CYCLICITY: (COMPACT,), ORIENTATION: (COMPACT, CYCLICITY),
                    LINES: (COMPACT, CYCLICITY, ORIENTATION)}
            for g in (*deps[group], group):
                folder, name, _ = SPHERE_SUPPLEMENTS[g]
                config += flat(name, paper / folder)
        else:
            config += flat("DulacCharts", Path("papers/dulac/formal"))
    elif group not in ENTRIES:
        if group in ("review-sharp-periods", EXAMPLE):
            config += flat("Supplement", src)
        src = targets.parent
        config += library("Review", src, [module(group)])
    elif group == "kneser":
        for name in ("Short", "AbelFormalization"):
            config += library(name, paper / "lean", [name], strict=False)
    if group in ENTRIES:
        config += flat("Supplement", src)
    cfg = CACHE / f"{group}.toml"
    cfg.write_text(config, encoding="utf-8")
    return ["lake", "-f", str(cfg)], src, targets


def read_targets(path):
    """Read theorem names with optional closed proposition names, in export order."""
    targets = {}
    for i, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
        parts = line.split()
        if not 1 <= len(parts) <= 2:
            raise SystemExit(f"Malformed target at {path}:{i}")
        name = parts[0]
        if name in targets:
            raise SystemExit(f"Repeated target at {path}:{i}: {name}")
        targets[name] = parts[1] if len(parts) == 2 else None
    if not targets:
        raise SystemExit(f"Empty target list: {path}")
    return targets


def check_export(path, targets):
    """Check bodies, pinned types and allowed axioms in the leanexport stream.

    A list of names checks just coverage and axioms. A mapping from
    read_targets also requires the indicated closed theorem types.
    """
    pinned = {}
    if isinstance(targets, dict):
        pinned = {tuple(n.split(".")): tuple(p.split(".")) for n, p in targets.items() if p}
    props = set(pinned.values())
    type_ids = {}
    pending = {tuple(n.split(".")) for n in targets}
    allowed = {tuple(n.split(".")) for n in ALLOWED_AXIOMS}
    names = {0: ()}
    # Decode by field name. Leading spaces and JSON key order must not
    # affect which axioms or declarations are checked.
    with path.open(encoding="utf-8") as stream:
        for line in stream:
            obj = json.loads(line)
            if "in" in obj:
                field = obj["str"] if "str" in obj else obj["num"]
                part = field["str"] if "str" in field else field["i"]
                names[obj["in"]] = (*names[field["pre"]], part)
            elif props and "const" in obj:
                const = obj["const"]
                name = names[const["name"]]
                if name in props and const["us"] == []:
                    type_ids[obj["ie"]] = name
            elif "thm" in obj:
                thm = obj["thm"]
                name = names[thm["name"]]
                if name in pinned:
                    actual = type_ids.get(thm.get("type"))
                    if actual != pinned[name] or thm.get("levelParams") != []:
                        raise SystemExit(f"Unexpected exported type for {'.'.join(name)}")
                if thm.get("value") is not None:
                    pending.discard(name)
            elif "axiom" in obj:
                ax = names[obj["axiom"]["name"]]
                if ax not in allowed:
                    raise SystemExit(f"Unexpected exported axiom {ax}")
    if pending:
        missing = sorted(".".join(n) for n in pending)
        raise SystemExit(f"Missing exported theorem bodies: {missing}")


def export_targets(env, entry, names, export):
    """Write a single stream with the targets in manifest order."""
    with export.open("wb") as stream:
        if sys.platform == "win32" and env:
            # Lake quotes every argument on Windows. The period target list
            # fits CreateProcess's limit only without the extra quoting.
            # Send names as data and let Python in Lake's environment launch
            # the exporter directly, using the same argv as a direct build.
            launch = ("import json, subprocess, sys; "
                      "sys.exit(subprocess.call(['leanexport', sys.argv[1], '--', "
                      "*json.load(sys.stdin)]))")
            subprocess.run([*env, sys.executable, "-c", launch, entry],
                           input=json.dumps(list(names)).encode("ascii"),
                           stdout=stream, check=True)
        else:
            subprocess.run([*env, "leanexport", entry, "--", *names],
                           stdout=stream, check=True)


def export_digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def external_replay(env, export):
    """Use the same export and axiom policy for both external checkers."""
    subprocess.run([*env, "lean4lean", "--import", export], check=True)
    with tempfile.TemporaryDirectory(dir=export.parent) as tmp:
        config = Path(tmp) / "nanoda.json"
        config.write_text(json.dumps({
            "use_stdin": False,
            "export_file_path": str(export.resolve()),
            "permitted_axioms": ALLOWED_AXIOMS,
            "unpermitted_axiom_hard_error": True,
            "num_threads": 6,
            "nat_extension": True,
            "string_extension": True,
        }), encoding="utf-8")
        subprocess.run([*env, "nanoda_bin", config], check=True)


def audit(group, lake, src, targets, replay, three_kernels=False, expected=None):
    if expected and not (replay or three_kernels):
        raise ValueError("An export comparison requires replay")
    entry = module(group)
    # A direct build can supply an already configured Lean environment.
    env = [*lake, "env"] if lake else []
    names = read_targets(targets)
    subprocess.run([*env, "lean", "--run", "scripts/AuditAdditions.lean",
                    entry, src, targets,
                    *(["papers/dulac/formal"] if group == "speissegger" else [])], check=True)
    if replay or three_kernels:
        export = CACHE / f"{group}.ndjson"
        export_targets(env, entry, names, export)
        digest = export_digest(export)
        check_export(export, names)
        subprocess.run([*env, "leanchecker", "--from-export", export], check=True)
        if three_kernels:
            external_replay(env, export)
        if export_digest(export) != digest:
            raise SystemExit(f"Export changed during replay: {export}")
        print(f"{digest}  {export.as_posix()}", flush=True)
        print("Kernel replay passed.", flush=True)
        if expected is None:
            print("Release byte identity was not checked.")
        elif digest != expected:
            raise SystemExit(f"Release byte mismatch for {group}, expected {expected}")
        else:
            print("Release bytes matched.")


def check(group, replay, three_kernels=False, expected=None):
    lake, src, targets = setup(group)
    subprocess.run([*lake, "build", "+" + module(group)], check=True)
    audit(group, lake, src, targets, replay, three_kernels, expected)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("group", choices=[*GROUPS, "original-supplements", "all", "reviews"],
                        help="'all' is an alias for 'original-supplements'. Neither runs the standalone proofs.")
    parser.add_argument("--dry-run", action="store_true",
                        help="List targets, coverage and omissions without a build, download or replay")
    parser.add_argument("--expect-release", nargs="?", const=CURRENT,
                        choices=sorted(p.parent.name for p in RECEIPTS.glob("*/exports.sha256")),
                        help=f"Require a matching export from the specified baseline (default {CURRENT})")
    parser.add_argument("--replay", action="store_true", help="Export targets and run leanchecker")
    parser.add_argument("--three-kernels", action="store_true",
                        help="Export targets and run leanchecker, lean4lean and Nanoda")
    args = parser.parse_args()
    os.chdir(ROOT)
    if args.expect_release and not (args.replay or args.three_kernels or args.dry_run):
        parser.error("--expect-release requires --replay, --three-kernels or --dry-run")
    groups = groups_for(args.group)
    hashes = expected_exports(args.expect_release, groups) if args.expect_release else {}
    if args.group == "all":
        print("'all' selects only the six original supplements. See docs/Claims.md.")
    show_plan(groups, args.expect_release, hashes)
    if args.dry_run:
        sys.exit(0)
    if args.group in SPHERE_SUPPLEMENTS:
        # Use the selected Lake project. An inherited path can shadow a
        # private proof with an object whose public interface is identical.
        for var in ("LEAN_PATH", "LEAN_SRC_PATH"):
            os.environ.pop(var, None)
    CACHE.mkdir(exist_ok=True)
    for group in groups:
        check(group, args.replay, args.three_kernels, hashes.get(group))
