"""Restore the Lean sources and verification records in a new directory."""
import hashlib
import json
from pathlib import Path
import re
import sys
from zipfile import ZipFile

SHA256 = "25651a1e1de1d5f90e4c414c114883da68eda1642846e8b1b6352adf052b6971"


def safe(part):
    return (re.fullmatch(r"[A-Za-z0-9_-]+(?:\.[A-Za-z0-9_-]+)*", part)
            and not re.fullmatch(r"CON|PRN|AUX|NUL|COM[0-9]|LPT[0-9]",
                                 part.split(".")[0].upper()))


def sources():
    anc = Path(__file__).resolve().parent
    # arXiv expands anc/. In Git the frozen JSON lives only in the ZIP.
    path = anc / "lean-sources.json"
    if path.is_file():
        raw = path.read_bytes()
    else:
        with ZipFile(anc.parent / "speissegger-arxiv.zip") as bundle:
            raw = bundle.read("anc/lean-sources.json")
    if hashlib.sha256(raw).hexdigest() != SHA256:
        sys.exit("Checksum mismatch for lean-sources.json")
    files = json.loads(raw)
    for name in files:
        if not all(safe(p) for p in name.split("/")):
            sys.exit("Unsafe path in lean-sources.json")
    # Keep the historical project name, pin and source hashes.
    for name in ("lean/lakefile.toml", "lean/lake-manifest.json"):
        old = "https://github.com/agerko1729/dulac-o-minimality.git"
        if files[name].count(old) != 1:
            sys.exit("Unexpected dependency URL")
        files[name] = files[name].replace(old, "https://github.com/agerko1729/o-minimality.git")
    return files


def main():
    if len(sys.argv) != 2 or not safe(sys.argv[1]):
        sys.exit("Usage: python extract.py new-folder")
    files = sources()
    root = Path(sys.argv[1])
    try:
        root.mkdir(mode=0o700)
    except FileExistsError:
        sys.exit("The destination already exists. Choose a new folder name.")
    for name, source in files.items():
        path = root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        with path.open("xb") as out:
            out.write(source.encode("utf-8"))
    print(f"Restored {len(files)} files in {root}.")


if __name__ == "__main__":
    main()
