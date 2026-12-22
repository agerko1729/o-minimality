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
    "EndpointRules": "dulac/endpoints",
    "KneserJets": "kneser/jets",
    "KneserVertex": "kneser/supplement",
    "GeneratedExp": "sharp-ln/exponential",
    "RolleComparison": "sharp-periods/oval-rolle",
}


def plan(entry):
    directory = checks.ROOT / "papers" / LOCAL[entry]
    project = directory.parent / "lean" if directory.parent.name == "kneser" else checks.ROOT
    src = Path(os.path.relpath(directory, project))
    home = Path(os.path.relpath(checks.ROOT, project))
    modules = sorted(p.stem for p in directory.glob("*.lean"))
    if entry not in modules or not checks.read_targets(directory / "targets.txt"):
        raise ValueError(f"Missing source or targets for {entry}")
    config = (project / "lakefile.toml").read_text(encoding="utf-8")
    config += checks.library(entry + "Supplement", src, modules)
    cfg = Path(".lake") / (entry + ".toml")
    lake = ["lake", "-f", str(cfg)]
    commands = [
        [*lake, "build", "+" + entry],
        [*lake, "env", "lean", "--root=" + str(home), "--run",
         str(home / "scripts/AuditAdditions.lean"), entry, str(src), str(src / "targets.txt")],
        # Recheck the new modules individually. External imports are trusted.
        *[[*lake, "env", "leanchecker", name] for name in modules],
    ]
    return project, cfg, config, commands


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("entry", choices=LOCAL)
    parser.add_argument("--dry-run", action="store_true", help="Show commands without building or writing")
    args = parser.parse_args()
    project, cfg, config, commands = plan(args.entry)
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


if __name__ == "__main__":
    main()
