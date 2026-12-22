"""Build, audit and replay the conditional arithmetic of the Legendre oval bound."""
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

if __package__:
    from . import check_extensions as checks
else:
    import check_extensions as checks


SRC = checks.ROOT / "papers/sharp-periods/oval"
TARGETS = SRC / "targets.txt"
REQUIRED = {
    "LegendreOval.degrees": "LegendreOval.DegreeBounds",
    "LegendreOval.cuts": "LegendreOval.CutBound",
    "LegendreOval.upper": "LegendreOval.UpperBound",
    "LegendreOval.example107": "LegendreOval.Example107",
}


def main():
    names = checks.read_targets(TARGETS)
    if names != REQUIRED:
        raise SystemExit("Unexpected arithmetic targets")
    version = subprocess.check_output(["lean", "--version"], text=True, cwd=checks.ROOT).strip()
    print(version, flush=True)
    if "eb6cafb7290e8bd5f2937522d8d804f58f02bafc" not in version:
        raise SystemExit("Use the pinned Lean 4.35.0 compiler")
    prefix = subprocess.check_output(["lean", "--print-prefix"], text=True, cwd=checks.ROOT).strip()
    with TemporaryDirectory() as tmp:
        env = dict(os.environ, LEAN_PATH=tmp, LEAN_ABORT_ON_PANIC="1")
        env.pop("LEAN_SRC_PATH", None)

        def run(tool, *args, stdout=None, cwd=SRC):
            suffix = ".exe" if os.name == "nt" else ""
            binary = Path(prefix) / "bin" / (tool + suffix)
            subprocess.run([binary, *args], env=env, cwd=cwd, stdout=stdout, check=True)

        run("lean", "-DwarningAsError=true", "-o", Path(tmp) / "Oval.olean", "Oval.lean")
        run("lean", "--run", "scripts/AuditAdditions.lean", "Oval", SRC, TARGETS, cwd=checks.ROOT)
        proof = Path(tmp) / "oval.ndjson"
        with proof.open("wb") as stream:
            run("leanexport", "Oval", "--", *names, stdout=stream)
        digest = checks.export_digest(proof)
        checks.check_export(proof, names)
        run("leanchecker", "--from-export", proof)
        if digest != checks.export_digest(proof):
            raise SystemExit("Proof export changed during replay")
        print("Accepted conditional arithmetic only.", proof.stat().st_size, "bytes, SHA256", digest)


if __name__ == "__main__":
    main()
