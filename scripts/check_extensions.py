"""Build and audit the additional Lean results. Run with Python 3.11 or later."""
import argparse
import hashlib
import json
import os
from pathlib import Path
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


def module(group):
    return REVIEW_ENTRIES[group] if group in REVIEW_ENTRIES else ENTRIES[group]


def check_sources(directory, files):
    """Never silently reuse an edited archive extraction."""
    for name, content in files.items():
        path = directory / name
        if not path.is_file() or path.read_bytes() != content:
            raise SystemExit(f"Source mismatch at {path}. Restore the pinned sources.")


def speissegger(anc):
    raw = (anc / "lean-sources.json").read_bytes()
    if hashlib.sha256(raw).hexdigest() != SPEISSEGGER_SHA:
        raise SystemExit("Unexpected Speissegger archive")
    dest = CACHE / f"speissegger-{SPEISSEGGER_SHA[:12]}"
    if not dest.exists():
        subprocess.run([sys.executable, (anc / "extract.py").resolve(), dest.name],
                       cwd=CACHE, check=True)
    check_sources(dest, {n: s.encode() for n, s in json.loads(raw).items() if n.endswith(".lean")})
    return dest / "lean"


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
    if group == "pfaffian":
        return ["lake"], Path("SharpPfaffian"), Path("docs/pfaffian-targets.txt")
    if group == "periods":
        return ["lake"], Path("SharpPeriods"), Path("docs/period-targets.txt")
    paper = Path("papers") / group.removeprefix("review-")
    src = paper / "formal"
    config = Path("lakefile.toml").read_text(encoding="utf-8")
    if group in REVIEW_ENTRIES:
        # Only the elliptic example imports a paper-specific library.
        if group == "review-sharp-periods":
            config += flat("Supplement", src)
        src = paper / "checks"
        config += library("Review", src, [module(group)])
    elif group == "speissegger":
        anc = paper / "anc"
        config += library("Speissegger", speissegger(anc), ["Speissegger"])
        config += flat("Ancillary", anc)
    elif group == "kneser":
        for name in ("Short", "AbelFormalization"):
            config += library(name, paper / "lean", [name], strict=False)
    if group not in REVIEW_ENTRIES:
        config += flat("Supplement", src)
    cfg = CACHE / f"{group}.toml"
    cfg.write_text(config, encoding="utf-8")
    return ["lake", "-f", str(cfg)], src, src / "targets.txt"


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


def audit(group, lake, src, targets, replay, three_kernels=False):
    entry = module(group)
    # A direct build can supply an already configured Lean environment.
    env = [*lake, "env"] if lake else []
    names = read_targets(targets)
    subprocess.run([*env, "lean", "--run", "scripts/AuditAdditions.lean",
                    entry, src, targets], check=True)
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


def check(group, replay, three_kernels=False):
    lake, src, targets = setup(group)
    subprocess.run([*lake, "build", "+" + module(group)], check=True)
    audit(group, lake, src, targets, replay, three_kernels)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("group", choices=[*ENTRIES, "all", *REVIEW_ENTRIES, "reviews"],
                        help="'all' checks the original groups. 'reviews' checks five new supplements.")
    parser.add_argument("--replay", action="store_true", help="Export targets and run leanchecker")
    parser.add_argument("--three-kernels", action="store_true",
                        help="Export targets and run leanchecker, lean4lean and Nanoda")
    args = parser.parse_args()
    os.chdir(ROOT)
    CACHE.mkdir(exist_ok=True)
    groups = {"all": ENTRIES, "reviews": REVIEW_ENTRIES}.get(args.group, [args.group])
    for group in groups:
        check(group, args.replay, args.three_kernels)
