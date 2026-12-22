"""Build and replay analytic-family bounds from the arXiv ancillary files."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

import extract

GROUPS = {
    "compact": ("CompactFamily", "CompactProof"),
    "cyclicity": ("LocalCyclicity", "CyclicityProof"),
    "orientation": ("Orientation", "OrientationProof"),
    "analytic-lines": ("AnalyticLines", "LineProof"),
}
# SHA-256 of sorted lines "<file SHA-256>  <path relative to anc/>\n".
# Includes the flat ancillary Lean imports, all four groups and the auditor.
SHA256 = "562d77e0fd27e044cd2f892610f1f1037dd72a23ff0ed6dd19fe549ef624231d"


def source_files(anc, base, auditor):
    """Logical ancillary paths mapped to files in the ZIP tree or checkout."""
    files = {p.name: p for p in anc.glob("*.lean")}
    for folder in GROUPS:
        directory = base / folder
        for p in [*directory.glob("*.lean"), directory / "targets.txt"]:
            files[f"{folder}/{p.name}"] = p
    files["audit/AuditAdditions.lean"] = auditor
    return files


def verify(files):
    h = hashlib.sha256()
    for name, p in sorted(files.items()):
        digest = hashlib.sha256(p.read_bytes()).hexdigest()
        h.update(f"{digest}  {name}\n".encode("ascii"))
    if h.hexdigest() != SHA256:
        sys.exit(f"Analytic-family source checksum mismatch: {h.hexdigest()}")


def configuration(anc, base):
    config = Path("lakefile.toml").read_text(encoding="utf-8")
    dirs = [("Ancillary", anc)] + [(lib, base / g) for g, (lib, _) in GROUPS.items()]
    for name, directory in dirs:
        path = Path(os.path.relpath(directory)).as_posix()
        roots = sorted(p.stem for p in directory.glob("*.lean"))
        config += (f'\n[[lean_lib]]\nname = "{name}"\nsrcDir = {json.dumps(path)}\n'
                   f'roots = {json.dumps(roots)}\n'
                   'leanOptions = { autoImplicit = false, warningAsError = true }\n')
    return config


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("group", nargs="?", choices=GROUPS, help="default: all four groups")
    parser.add_argument("--dry-run", action="store_true",
                        help="verify sources and print the targets without running Lake or Lean")
    args = parser.parse_args()
    anc = Path(__file__).resolve().parent
    project = Path.cwd()
    if project.name != "lean" or not (project / "lake-manifest.json").is_file():
        parser.error("run from the extracted lean/ directory (see README.txt)")
    if (anc / "lean-sources.json").is_file():
        base, auditor = anc, anc / "audit/AuditAdditions.lean"
    else:
        base, auditor = anc.parent, anc.parents[2] / "scripts/AuditAdditions.lean"
    verify(source_files(anc, base, auditor))
    for name, source in extract.sources().items():
        if name.startswith("lean/") and (project.parent / name).read_bytes() != source.encode():
            sys.exit(f"Extracted project differs from lean-sources.json at {name}")
    print("Verified the standalone project and analytic-family sources.", flush=True)
    config = configuration(anc, base)
    cfg = Path(".lake/analytic-families.toml")
    lake = ["lake", "-f", str(cfg)]
    if not args.dry_run:
        sys.path.insert(0, str(project))
        from inspect_export import inspect
        for var in ("LEAN_PATH", "LEAN_SRC_PATH"):
            os.environ.pop(var, None)
        cfg.parent.mkdir(exist_ok=True)
        cfg.write_text(config, encoding="utf-8")
    for group in ([args.group] if args.group else GROUPS):
        entry = GROUPS[group][1]
        folder = base / group
        targets = folder / "targets.txt"
        pairs = dict(line.split() for line in targets.read_text(encoding="utf-8").splitlines())
        for name, prop in pairs.items():
            print(f"{entry}: {name} : {prop}", flush=True)
        if args.dry_run:
            continue
        subprocess.run([*lake, "build", "+" + entry], check=True)
        subprocess.run([*lake, "env", "lean", f"--root={auditor.parent}", "--run", auditor,
                        entry, folder, targets], check=True)
        export = cfg.parent / f"{entry}.ndjson"
        with export.open("wb") as out:
            subprocess.run([*lake, "env", "leanexport", entry, "--", *pairs],
                           stdout=out, check=True)
        digest = inspect(export, list(pairs), pairs)
        subprocess.run([*lake, "env", "leanchecker", "--from-export", export], check=True)
        with export.open("rb") as stream:
            if hashlib.file_digest(stream, "sha256").hexdigest() != digest:
                sys.exit(f"Export changed during replay: {export}")
        print(f"{entry}: kernel replay passed.", flush=True)


if __name__ == "__main__":
    main()
