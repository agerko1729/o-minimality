"""Check the source bytes cited in the paper. No Lean check runs here."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
from zipfile import ZipFile

HERE = Path(__file__).resolve().parent
root = HERE / "lean"
bundle_sha = "6f58e6171e3f1eda656acb7a15d61bee4bfd69286aa8f64348260cea2b26a11c"
manifest_sha = "9054910b09346ace75345cb70318b78d27bef5fb50bd4d4120ec76d69a7d433c"


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--restore-helpers", action="store_true",
                        help="Restore the two historical scripts required by the frozen manifest")
    args = parser.parse_args()
    with ZipFile(HERE / "arxiv-source.zip") as archive:
        bundle = archive.read("anc/sources.json")
    require(sha256(bundle).hexdigest() == bundle_sha, "Archive digest mismatch")
    archive_inputs = json.loads(bundle)
    helpers = {"build.py", "check.ps1"}
    missing = set()
    inputs = {}
    manifest = (root / "source-sha256.txt").read_bytes()
    require(sha256(manifest).hexdigest() == manifest_sha, "Manifest mismatch")
    for entry in manifest.decode().splitlines():
        expected, name = entry.split(maxsplit=1)
        if name in helpers and not (root / name).exists():
            missing.add(name)
            raw = archive_inputs[name].encode()
        else:
            raw = (root / name).read_bytes()
        require(sha256(raw).hexdigest() == expected, "Mismatch in " + name)
        inputs[name] = raw.decode("utf-8")
    require(len(inputs) == 718, "Incomplete manifest")
    for name in ("LICENSE", "UPSTREAM.md", "verification.json", "source-sha256.txt",
                 "CrossCheck/Challenge.lean", "CrossCheck/ChallengeProof.lean",
                 "CrossCheck/crosscheck.py", "CrossCheck/Control.lean",
                 "CrossCheck/controls.py", "CrossCheck/cache.py"):
        inputs[name] = (root / name).read_bytes().decode("utf-8")
    encoded = (json.dumps(inputs, ensure_ascii=False, sort_keys=True, indent=1) + "\n").encode()
    require(sha256(encoded).hexdigest() == bundle_sha, "Supplement mismatch")
    paper = (HERE / "paper.tex").read_bytes()
    require(bundle_sha.encode() in paper, "Source digest absent in paper")
    files = {
        "anc/Challenge.lean": root / "CrossCheck/Challenge.lean",
        "anc/LICENSE.txt": root / "LICENSE",
        "anc/checked.json": HERE / "checks/checked.json",
        "anc/controls.json": HERE / "checks/controls.json",
    }
    # These two release files live only in the package.
    packed = {
        "anc/unpack.py": "eb0fd9f2580cddf08a0841f2a4da266305ef9df6a12efa56e992efd07b64a339",
        "anc/README.txt": "ef0b7bb63f0e2b4560313de0f6d86bf1db9691e1f22dfb9af36426e6b9a57831",
    }
    with ZipFile(HERE / "arxiv-source.zip") as archive:
        names = archive.namelist()
        require(len(names) == len(set(names)), "Duplicate archive entry")
        require(set(names) == {"main.tex", "anc/sources.json"} | set(files) | set(packed),
                "Unexpected archive inventory")
        require(archive.read("main.tex") == paper, "Stale TeX in arXiv package")
        require(archive.read("anc/sources.json") == encoded, "Stale Lean bundle in arXiv package")
        for name, path in files.items():
            require(archive.read(name) == path.read_bytes(), "Stale archive entry " + name)
        for name, digest in packed.items():
            require(sha256(archive.read(name)).hexdigest() == digest, "Mismatch in " + name)
    checked = json.loads((HERE / "checks/checked.json").read_bytes())
    for name, digest in checked["input_sha256"].items():
        if not name.startswith(".lake/"):
            require(sha256(inputs[name].encode()).hexdigest() == digest, "Mismatch in " + name)
    if args.restore_helpers:
        for name in sorted(missing):
            with (root / name).open("xb") as out:
                out.write(inputs[name].encode())
            print("Restored frozen manifest entry", name)
    print("Matched 728 source and documentation files, including 715 Lean files.")
    print("Matched the TeX, release sources and comparison records in the arXiv package.")
    print("This checks bytes only. See README.md for the proof checks.")


if __name__ == "__main__":
    main()
