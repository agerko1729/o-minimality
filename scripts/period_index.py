"""Find period supplement modules and notes, or emit the complete index as TSV."""

import argparse
from pathlib import Path
import re


ROOT = Path(__file__).resolve().parents[1]
FORMAL = ROOT / "papers/sharp-periods/formal"
GUIDES = FORMAL / "guides"
NOTE = re.compile(r"^- \[(Period\w+)\]\((\w+\.md)#(period\w+)\)", re.MULTILINE)
SECTION = re.compile(r'<a name="(period\w+)-([^"]+)"></a>')
IMPORT = re.compile(r"(?:(?:public|meta)\s+)*import\s+(?:all\s+)?([\w.]+)")


def relative(file):
    return file.relative_to(ROOT).as_posix()


def notes():
    return {name: f"{relative(GUIDES / guide)}#{anchor}"
            for name, guide, anchor in NOTE.findall(
                (GUIDES / "modules.md").read_text(encoding="utf-8"))}


def redirects(index):
    """Preserve the old filename and the old fragment as separate lookup keys."""
    old = {note: relative(FORMAL / name / "README.md") for name, note in index.items()}
    links = {path: note for note, path in old.items()}
    for guide in GUIDES.glob("*.md"):
        for anchor, section in SECTION.findall(guide.read_text(encoding="utf-8")):
            note = f"{relative(guide)}#{anchor}"
            links[f"{old[note]}#{section}"] = f"{note}-{section}"
    return links


def sources():
    return {".".join(file.relative_to(FORMAL).with_suffix("").parts): file
            for file in FORMAL.rglob("*.lean")}


def imports(file):
    """Read the explicit, one-per-line import headers used in the supplement."""
    with file.open(encoding="utf-8") as source:
        for line in source:
            line = line.split("--", 1)[0].strip()
            if not line or line in ("module", "prelude"):
                continue
            match = IMPORT.fullmatch(line)
            if not match:
                break
            yield match[1]


def module_row(name, files, index):
    file = files[name]
    return name, relative(file), index.get(name.split(".")[0], ""), " ".join(imports(file))


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("name", nargs="?", help="dotted import or a former README path")
    group.add_argument("--all", action="store_true", help="list every module")
    group.add_argument("--redirects", action="store_true", help="list former README paths")
    args = parser.parse_args(argv)
    index = notes()
    name = (args.name or "").replace("\\", "/").removeprefix("./")
    if args.redirects or "/" in name:
        links = redirects(index)
        if name and not name.startswith(relative(FORMAL) + "/"):
            name = f"{relative(FORMAL)}/{name}"
        if name and name not in links:
            base = links.get(name.split("#")[0])
            if base:
                parser.error(f"unknown subsection, see {base}")
            parser.error(f"unknown former README path {name}")
        print("former_path\tnote")
        for key in sorted(links) if args.redirects else [name]:
            print(key, links[key], sep="\t")
    else:
        files = sources()
        if not args.all and name not in files:
            parser.error(f"unknown period supplement module {name}")
        print("module\tsource\tnote\timports")
        for key in sorted(files) if args.all else [name]:
            print(*module_row(key, files, index), sep="\t")


if __name__ == "__main__":
    main()
