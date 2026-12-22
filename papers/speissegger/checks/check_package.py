"""Check or assemble the sphere submission and verify the displayed statements.

Use --show lean/Speissegger/InitialValue/Question.lean to read a source
without extracting or building the standalone project.
"""
import argparse
import hashlib
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

ROOT = Path(__file__).resolve().parents[1]
# Proof payload of the standalone project at e59218c.
SHA256 = "25651a1e1de1d5f90e4c414c114883da68eda1642846e8b1b6352adf052b6971"
FROZEN = "anc/lean-sources.json"
ZIP = ROOT / "speissegger-arxiv.zip"


def excerpts(payload):
    for title, path, start, stop in [
        ("Initial value question", "InitialValue/Question", "def Solves", "end Speissegger.InitialValue"),
        ("Cycle count", "CycleQuestion", "def Periodic", "def pairs"),
    ]:
        source = payload[f"lean/Speissegger/{path}.lean"]
        yield title, source[source.index(start):source.index(stop)].rstrip()


def check_guide(body, payload):
    for title, source in excerpts(payload):
        parts = body.split(f"\n### {title}\n")
        if len(parts) != 2:
            sys.exit(f"Expected one README heading for {title}")
        section = parts[1].split("\n##", 1)[0]
        if section.count("```lean\n") != 1 or f"```lean\n{source}\n```" not in section:
            sys.exit(f"The README excerpt for {title} differs from the proof archive")


def verify_zip(path, files):
    with ZipFile(path) as z:
        names = z.namelist()
        if len(names) != len(set(names)):
            sys.exit("Duplicate ZIP entry")
        if set(names) != set(files):
            sys.exit("ZIP and source paths differ: " + ", ".join(sorted(set(names) ^ set(files))))
        for name, data in files.items():
            if z.read(name) != data:
                sys.exit(f"ZIP contents differ from {name}")


def pack(files):
    # Fixed metadata and sorted paths avoid dependence on checkout timestamps.
    with TemporaryDirectory(dir=ROOT) as tmp:
        path = Path(tmp) / ZIP.name
        with ZipFile(path, "w") as z:
            for name, data in sorted(files.items()):
                info = ZipInfo(name)
                info.create_system = 3
                info.external_attr = 0o100644 << 16
                z.writestr(info, data, compress_type=ZIP_DEFLATED, compresslevel=9)
        verify_zip(path, files)
        path.replace(ZIP)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--show", metavar="ARCHIVE_PATH",
                      help="print an archived file after checking the package")
    mode.add_argument("--pack", action="store_true",
                      help="update the ZIP using its pinned original payload and the checked sources")
    args = parser.parse_args()

    anc = ROOT / "anc"
    with ZipFile(ZIP) as z:
        frozen = z.read(FROZEN)
        if hashlib.sha256(frozen).hexdigest() != SHA256:
            sys.exit("The embedded proof archive differs from the pinned edition")
    sys.path.insert(0, str(anc))
    from extract import sources
    payload = sources()
    lean = {n for n in payload if n.startswith("lean/")}
    for name in sorted(lean):
        if (ROOT / name).read_bytes() != payload[name].encode():
            sys.exit(f"Source tree differs from pinned extraction at {name}")
    for path in (ROOT / "lean").rglob("*.lean"):
        if ".lake" not in path.parts and path.relative_to(ROOT).as_posix() not in lean:
            sys.exit(f"Unpinned Lean source {path}")
    if (ROOT / "lean/THIRD-PARTY.txt").read_bytes() != payload["checks/third-party.txt"].encode():
        sys.exit("Visible and archived third-party notices differ")
    key = "lean/Speissegger/TwoConjectures.lean"
    if (anc / "TwoConjectures.lean").read_bytes() != payload[key].encode("utf-8"):
        sys.exit("Visible and embedded TwoConjectures.lean differ")

    import check_sphere
    sphere = check_sphere.source_files(anc, ROOT, ROOT.parents[1] / "scripts/AuditAdditions.lean")
    check_sphere.verify(sphere)
    files = {"main.tex": (ROOT / "main.tex").read_bytes(), FROZEN: frozen}
    files.update(("anc/" + name, path.read_bytes()) for name, path in sphere.items())
    for p in anc.iterdir():
        if p.is_file() and p.suffix in {".txt", ".py"}:
            files["anc/" + p.name] = p.read_bytes()
    check_guide((ROOT / "README.md").read_text(encoding="utf-8"), payload)
    if args.pack:
        pack(files)
    else:
        verify_zip(ZIP, files)

    if args.show:
        if args.show in payload:
            sys.stdout.buffer.write(payload[args.show].encode("utf-8"))
        elif args.show in files:
            sys.stdout.buffer.write(files[args.show])
        else:
            parser.error(f"unknown archive path {args.show}")
    else:
        print(f"Checked {len(files)} ZIP entries, archived statements and README excerpts.")


if __name__ == "__main__":
    main()
