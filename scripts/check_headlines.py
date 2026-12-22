"""Build, audit and replay the headline results of one or all five papers."""
import argparse
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import sys
import tempfile

if __package__:
    from . import check_extensions as checks
else:
    import check_extensions as checks


PAPERS = {
    "dulac": ("DulacOmin",),
    "speissegger": ("sphere", "compact-speissegger", "lines-speissegger"),
    "kneser": ("tetration",),
    "sharp-ln": ("SharpLN", "pfaffian"),
    "sharp-periods": ("review-sharp-periods",),
}
ROOT_AUDITS = {
    "DulacOmin": ("Audit.lean", "docs/targets.txt"),
    "SharpLN": ("SharpLNAudit.lean", "docs/sharp-ln-targets.txt"),
}
STANDALONE = {"sphere": "papers/speissegger/lean", "tetration": "papers/kneser/lean"}
# Refuse a reduced selection even if the remaining theorems passed their audit.
# The two root audits test the APIs separately and export theorems by name.
REQUIRED = {
    "DulacOmin": {"DulacOmin.physical_maps": None, "DulacOmin.dulac_transition": None,
                  "DulacOmin.families": None, "DulacOmin.first_returns": None,
                  "DulacOmin.periodic_orbits": None, "DulacOmin.limit_cycle_bound": None},
    "SharpLN": {"SharpLN.sharp_ln_exp_original": None},
    "pfaffian": {
        "SharpLN.Pfaffian.sharp_ln_pfaffian_original": "SharpLN.Pfaffian.OriginalClaims",
        "SharpLN.Pfaffian.all_choices": "SharpLN.Pfaffian.AllChoices",
        "SharpLN.Pfaffian.input_comparison": "SharpLN.Pfaffian.InputComparison",
    },
    "sphere": {"Speissegger.two_conjectures": "Speissegger.Plain.TwoConjectures",
               "Speissegger.initial_value_answer": "Speissegger.InitialValue.Conjecture",
               "Speissegger.Methods.verified": "Speissegger.Methods.Claims",
               "Speissegger.Appendix.bounded": "Speissegger.Bounds.Claim"},
    "compact-speissegger": {
        "Speissegger.CompactFamily.global_finiteness": "Speissegger.CompactFamily.GlobalFiniteness",
        "Speissegger.CompactFamily.ambient_finiteness": "Speissegger.CompactFamily.AmbientFiniteness",
        "Speissegger.CompactFamily.planar_finiteness": "Speissegger.CompactFamily.PlanarFiniteness",
    },
    "lines-speissegger": {
        "Speissegger.AnalyticLines.global_finiteness": "Speissegger.AnalyticLines.GlobalFiniteness",
    },
    "tetration": {"KneserChallenge.verified": "KneserChallenge.Statement",
                  "Short.Full.real_tetration_oMinimal": "Short.Full.RealTheorem"},
    "review-sharp-periods": {"SharpPeriods.theorem11": "SharpPeriods.Theorem11"},
}


def require_targets(group, names):
    for name, prop in REQUIRED[group].items():
        if name not in names or names[name] != prop:
            raise ValueError(f"Missing target or wrong type for {name}")


def groups(paper):
    chosen = PAPERS if paper == "all" else [paper]
    return [g for p in chosen for g in PAPERS[p]]


def targets(group):
    if group in ROOT_AUDITS:
        return Path(ROOT_AUDITS[group][1])
    return checks.target_file(group)


def revision():
    if subprocess.check_output(["git", "status", "--porcelain"]).strip():
        raise ValueError("Use a clean Git checkout for a replay receipt")
    return subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()


def prepare(selected, fresh):
    directories = {Path(".")} | {Path(STANDALONE[g]) for g in selected if g in STANDALONE}
    if fresh:
        for directory in directories:
            if (directory / ".lake").exists():
                raise ValueError(f"--fresh requires a checkout without {directory / '.lake'}")
    for var in ("LEAN_PATH", "LEAN_SRC_PATH"):
        os.environ.pop(var, None)
    os.environ.update(LEAN_ABORT_ON_PANIC="1", PYTHONDONTWRITEBYTECODE="1", PYTHONUTF8="1")
    if fresh:
        os.environ.update(LAKE_NO_CACHE="true", LAKE_ARTIFACT_CACHE="false",
                          LAKE_CACHE_DIR="", MATHLIB_NO_CACHE_ON_UPDATE="1")
    ver = subprocess.check_output(["lean", "--version"], text=True).strip()
    if "eb6cafb7290e8bd5f2937522d8d804f58f02bafc" not in ver:
        raise ValueError("Expected the pinned Lean 4.35.0 release, found " + ver)
    sysroot = subprocess.check_output(["lean", "--print-prefix"], text=True).strip()
    os.environ["PATH"] = str(Path(sysroot) / "bin") + os.pathsep + os.environ["PATH"]
    programs = ["lake", "leanexport", "leanchecker"]
    if "sphere" in selected:
        programs.append("con-ron")
    if "tetration" in selected:
        programs.extend(["lean4lean", "nanoda_bin"])
    for command in programs:
        if not shutil.which(command):
            raise ValueError("Missing executable " + command)
    return ver


def record(path):
    size = path.stat().st_size
    if not size:
        raise ValueError(f"Empty output {path}")
    return {"path": path.as_posix(), "sha256": checks.export_digest(path), "bytes": size}


def replay(group, out, log=None):
    dry = log is None
    cwd = STANDALONE.get(group, ".")
    print(f"\n{group} in {cwd}", flush=True)
    for name, prop in REQUIRED[group].items():
        print(" ", name, prop or "(name only)", flush=True)
    commands = []

    def run(*argv, stdout=None, label=None, outputs=()):
        cmd = [sys.executable if arg == "python" else str(arg) for arg in argv]
        commands.append(cmd)
        print(" ", label or " ".join(map(str, argv)), flush=True)
        if dry:
            return
        log.write(("\n" + cwd + " " + json.dumps(cmd) + "\n").encode("utf-8"))
        log.flush()
        prior = {p: p.stat().st_mtime_ns for p in outputs if p.exists()}
        if stdout is None:
            subprocess.run(cmd, cwd=cwd, stdout=log, stderr=subprocess.STDOUT, check=True)
        else:
            with stdout.open("xb") as stream:
                subprocess.run(cmd, cwd=cwd, stdout=stream, stderr=log, check=True)

        for path in outputs:
            if not path.is_file() or path.stat().st_mtime_ns == prior.get(path):
                raise ValueError(f"No new output at {path}")

    statement = None
    if group in STANDALONE:
        base = Path(cwd) / ".lake"
        if group == "sphere":
            run("python", "../checks/check_package.py")
            run("lake", "build")
            checker = ("python", "../anc/check_methods.py")
            folder = base / "methods"
            proof, statement = folder / "proof/export.ndjson", folder / "statement/export.ndjson"
            manifest = folder / "targets.txt"
        else:
            run("python", "../check_sources.py", "--restore-helpers")
            run("lake", "build", "Short")
            checker = ("lake", "env", "python", "CrossCheck/crosscheck.py")
            folder = base / "crosscheck"
            proof, statement = folder / "proof.ndjson", folder / "statements.ndjson"
            manifest = folder / "theorems.txt"
        run(*checker, outputs=(proof, statement, manifest, folder / "pairs.json"))
        if not dry:
            pairs = json.loads((folder / "pairs.json").read_text(encoding="utf-8"))
            names = {n: pairs.get(n) for n in checks.read_targets(manifest)}
            require_targets(group, names)
    else:
        manifest = targets(group)
        names = checks.read_targets(manifest)
        require_targets(group, names)
        if group in ROOT_AUDITS:
            proof = out / (group + ".ndjson")
            run("lake", "build", group)
            run("lake", "env", "lean", ROOT_AUDITS[group][0])
            run("lake", "env", "leanexport", group, "--", *names, stdout=proof,
                label=f"lake env leanexport {group} -- <names from {manifest}> > {proof}")
            if not dry:
                digest = checks.export_digest(proof)
                checks.check_export(proof, names)
            run("lake", "env", "leanchecker", "--from-export", proof)
            if not dry and checks.export_digest(proof) != digest:
                raise ValueError(f"Export changed during replay of {group}")
        else:
            proof = Path(".lake") / (group + ".ndjson")
            flags = ("--expect-release",) if group in checks.SPHERE_SUPPLEMENTS else ()
            run("python", "scripts/check_extensions.py", group, "--replay", *flags, outputs=(proof,))
    if not dry:
        result = {"directory": cwd, "commands": commands, "required": REQUIRED[group],
                  "manifest": record(manifest), "target_count": len(names), "proof": record(proof)}
        if statement is not None:
            result.update(statement=record(statement), pairs=record(folder / "pairs.json"))
        return result


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("paper", choices=["all", *PAPERS], default="all", nargs="?")
    parser.add_argument("--dry-run", action="store_true", help="show scope and commands without building")
    parser.add_argument("--fresh", action="store_true", help="refuse local builds and disable Lake caches")
    parser.add_argument("--only", choices=PAPERS["speissegger"],
                        help="select one sphere proof group")
    args = parser.parse_args(argv)
    if args.only and args.paper != "speissegger":
        parser.error("--only requires paper speissegger")
    os.chdir(checks.ROOT)
    selected = [args.only] if args.only else groups(args.paper)
    print("Selected groups", ", ".join(selected))
    print("Omitted headline groups", ", ".join(g for g in groups("all") if g not in selected) or "none")
    print("Local cyclicity, the full period supplement and mutation controls are separate checks.")
    if args.dry_run:
        for group in selected:
            replay(group, Path(".lake/headlines-RUN"))
        return
    head = revision()
    version = prepare(selected, args.fresh)
    Path(".lake").mkdir(exist_ok=True)
    out = Path(tempfile.mkdtemp(prefix="headlines-", dir=".lake")).resolve().relative_to(Path.cwd())
    print("Build and replay log", out / "run.log", flush=True)
    data = {"revision": head, "lean": version, "platform": platform.platform(),
            "fresh": args.fresh, "started": datetime.now(timezone.utc).isoformat()}
    with (out / "run.log").open("wb") as log:
        data["results"] = {group: replay(group, out, log) for group in selected}
    if revision() != head:
        raise ValueError("Git revision changed during verification")
    data["finished"] = datetime.now(timezone.utc).isoformat()
    data["log"] = record(out / "run.log")
    receipt = out / "passed.json"
    receipt.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")
    print("Selected proofs accepted. Receipt", receipt, flush=True)


if __name__ == "__main__":
    main()
