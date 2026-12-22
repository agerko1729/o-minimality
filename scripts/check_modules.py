"""Compile, audit and recheck just one supplementary result in its pinned project."""
import argparse
import os
from pathlib import Path
import subprocess

if __package__:
    from . import check_extensions as checks
else:
    import check_extensions as checks


# Each source directory has a separate manifest. All modules in the directory
# must occur in the chosen import closure, even if the file has no targets.
LOCAL = {
    "EndpointExpansion": "dulac/endpoints",
    "KneserFinite": "kneser/jets",
    "KneserVertex": "kneser/supplement",
    "GeneratedExp": "sharp-ln/exponential",
    "LeafCosts": "sharp-ln/leaves",
    "OvalBound": "sharp-periods/oval-rolle",
}

# Historical commands should still check the entire source directory.
ALIASES = {"RolleComparison": "OvalBound", "EndpointRules": "EndpointExpansion",
           "KneserJets": "KneserFinite"}


def plan(entry, replay=False):
    directory = checks.ROOT / "papers" / LOCAL[entry]
    project = directory.parent / "lean" if directory.parent.name == "kneser" else checks.ROOT
    src = Path(os.path.relpath(directory, project))
    home = Path(os.path.relpath(checks.ROOT, project))
    modules = sorted(p.stem for p in directory.glob("*.lean"))
    if entry not in modules or not checks.read_targets(directory / "targets.txt"):
        raise ValueError(f"Missing source or targets for {entry}")
    config = (project / "lakefile.toml").read_text(encoding="utf-8")
    if entry == "KneserFinite":
        config += checks.library("Simultaneous", src.parent / "checks", ["Simultaneous.Height"])
    config += checks.library(entry + "Supplement", src, modules)
    cfg = Path(".lake") / (entry + ".toml")
    lake = ["lake", "-f", str(cfg)]
    commands = [
        [*lake, "build", "+" + entry],
        [*lake, "env", "lean", "--root=" + str(home), "--run",
         str(home / "scripts/AuditAdditions.lean"), entry, str(src), str(src / "targets.txt")],
    ]
    if not replay:
        # Recheck the new modules individually. External imports are trusted.
        commands.extend([*lake, "env", "leanchecker", name] for name in modules)
    return project, cfg, config, commands


def replay_targets(entry, project, prefix, env, dry_run=False):
    """Replay the reachable proof terms, including imported dependencies."""
    names = checks.read_targets(checks.ROOT / "papers" / LOCAL[entry] / "targets.txt")
    export = project / ".lake" / f"{entry}.ndjson"
    write = [*prefix, "leanexport", entry, "--", *names]
    read = [*prefix, "leanchecker", "--from-export", str(export)]
    print(" ".join(write), ">", export, flush=True)
    if not dry_run:
        with export.open("wb") as stream:
            subprocess.run(write, cwd=project, env=env, stdout=stream, check=True)
        digest = checks.export_digest(export)
        checks.check_export(export, names)
    print(" ".join(read), flush=True)
    if not dry_run:
        subprocess.run(read, cwd=project, env=env, check=True)
        if checks.export_digest(export) != digest:
            raise SystemExit("Export changed during replay")
        print(f"{entry}: {export.stat().st_size} bytes, SHA-256 {digest}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("entry", choices=[*LOCAL, *ALIASES])
    parser.add_argument("--replay", action="store_true",
                        help="Export and replay the targets including dependencies")
    parser.add_argument("--dry-run", action="store_true", help="Show commands without building or writing")
    args = parser.parse_args()
    entry = ALIASES.get(args.entry, args.entry)
    project, cfg, config, commands = plan(entry, args.replay)
    print("Working directory", project.relative_to(checks.ROOT))
    if not args.dry_run:
        (project / ".lake").mkdir(exist_ok=True)
        (project / cfg).write_text(config, encoding="utf-8")
    env = dict(os.environ, LEAN_ABORT_ON_PANIC="1")
    for var in ("LEAN_PATH", "LEAN_SRC_PATH"):
        env.pop(var, None)
    for command in commands:
        print(" ".join(command), flush=True)
        if not args.dry_run:
            subprocess.run(command, cwd=project, env=env, check=True)
    if args.replay:
        replay_targets(entry, project, ["lake", "-f", str(cfg), "env"], env, args.dry_run)


if __name__ == "__main__":
    main()
