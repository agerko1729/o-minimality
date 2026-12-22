"""Check the correspondence submission and the displayed Lean statements.

Use --show lean/Speissegger/InitialValue/Question.lean to read a source
without extracting or building the standalone project.
"""
import argparse
import hashlib
from pathlib import Path
import sys
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parents[1]
# Proof payload of the standalone project at e59218c.
SHA256 = "25651a1e1de1d5f90e4c414c114883da68eda1642846e8b1b6352adf052b6971"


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


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--show", metavar="ARCHIVE_PATH",
                        help="print an embedded file after checking the package")
    args = parser.parse_args()

    anc = ROOT / "anc"
    with ZipFile(ROOT / "speissegger-arxiv.zip") as z:
        if hashlib.sha256(z.read("anc/lean-sources.json")).hexdigest() != SHA256:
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

    expected = {"main.tex"}
    for p in anc.iterdir():
        if p.is_file() and p.suffix in {".lean", ".json", ".txt", ".py"}:
            expected.add(p.relative_to(ROOT).as_posix())
    with ZipFile(ROOT / "speissegger-arxiv.zip") as z:
        names = z.namelist()
        if len(names) != len(set(names)):
            sys.exit("Duplicate ZIP entry")
        if set(names) != expected | {"anc/lean-sources.json"}:
            sys.exit("ZIP and source paths differ: " + ", ".join(sorted(set(names) ^ expected)))
        for name in sorted(expected):
            if z.read(name) != (ROOT / name).read_bytes():
                sys.exit(f"ZIP contents differ from {name}")
    check_guide((ROOT / "README.md").read_text(encoding="utf-8"), payload)

    if args.show:
        if args.show not in payload:
            parser.error(f"unknown archive path {args.show}")
        sys.stdout.buffer.write(payload[args.show].encode("utf-8"))
    else:
        print(f"Checked {len(names)} ZIP entries, archived statements and README excerpts.")


if __name__ == "__main__":
    main()
