"""Check the five PDFs offline. Requires pypdf 6 and the linked Git history."""
import argparse
from pathlib import Path
import re
import subprocess
from urllib.parse import unquote, urlsplit

from pypdf import PdfReader

ROOT = Path(__file__).resolve().parents[1]
REPO = "https://github.com/agerko1729/o-minimality/"


def repository_link(url, pinned, moving, candidate=None):
    if not url.startswith(REPO):
        return
    parts = unquote(urlsplit(url[len(REPO):]).path).split("/")
    if parts[0] not in ("tree", "blob"):
        return
    revision, path = parts[1], "/".join(parts[2:])
    if revision == "main" or revision == candidate:
        if not (ROOT / path).exists():
            raise SystemExit(f"Missing current path {url}")
        moving.add(path)
    elif re.fullmatch("[0-9a-f]{40}", revision):
        pinned.add(f"{revision}:{path}")
    elif re.fullmatch(r"review-\d{4}-\d{2}-\d{2}-r\d+", revision):
        pinned.add(f"refs/tags/{revision}:{path}")
    else:
        raise SystemExit(f"Unrecognized Git revision in {url}")


def check_pdf(path, pinned, moving, candidate, edition):
    pdf = PdfReader(path)
    names = pdf.named_destinations
    count = len(pdf.pages)
    contact = proof_link = False
    links = 0
    for name, dest in names.items():
        n = pdf.get_destination_page_number(dest)
        if n is None or not 0 <= n < count:
            raise SystemExit(f"Out-of-range destination {name} in {path}")
    for n, page in enumerate(pdf.pages, 1):
        text = page.extract_text()
        if not text.strip() or "??" in text:
            raise SystemExit(f"Empty page or unresolved reference in {path} p. {n}")
        for ref in page.get("/Annots", []):
            item = ref.get_object()
            action = item.get("/A", {})
            if "/Dest" in item or action.get("/S") == "/GoTo":
                # The five TeX sources use named targets for internal links.
                name = item.get("/Dest", action.get("/D"))
                if not isinstance(name, str) or name not in names:
                    raise SystemExit(f"Unknown destination {name} in {path} p. {n}")
                links += 1
            url = action.get("/URI", "")
            contact |= url == REPO + "issues" and n == 1
            if n == 1 and url.startswith((REPO + "tree/" + edition + "/",
                                          REPO + "blob/" + edition + "/")):
                proof_link = True
            repository_link(url, pinned, moving, candidate)
    if not proof_link:
        raise SystemExit(f"No link to the proof edition {edition} on page 1 of {path}")
    if not contact:
        raise SystemExit(f"Missing project contact on page 1 of {path}")
    print(f"{path.parent.name}  {count} pages, {links} internal links, {len(names)} destinations")
    return count


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--candidate", action="store_true",
                      help="Check edition paths in this checkout before publishing the tag")
    mode.add_argument("--tag", help="Require this published tag in the citations")
    opts = parser.parse_args()
    bib = (ROOT / "CITATION.bib").read_text(encoding="utf-8")
    urls = re.findall(r"url\s*=\s*\{(" + re.escape(REPO) + r"[^}]+)\}", bib)
    versions = {url[len(REPO):].split("/")[1] for url in urls}
    if len(urls) != 6 or len(versions) != 1 or "main" in versions:
        raise SystemExit("Expected five paper citations and software at one fixed revision")
    edition = next(iter(versions))
    if not re.fullmatch(r"review-\d{4}-\d{2}-\d{2}-r\d+", edition):
        raise SystemExit(f"Expected a fixed edition tag, found {edition}")
    if opts.tag and edition != opts.tag:
        raise SystemExit(f"Citation tag {edition} differs from {opts.tag}")
    candidate = edition if opts.candidate else None
    if candidate:
        print(f"Checking {candidate} against checkout files. Tag not verified.")
    receipt = (ROOT / "docs" / "review-files.sha256").read_text(encoding="ascii")
    pdfs = [ROOT / line.split("  ")[1] for line in receipt.splitlines() if line.endswith(".pdf")]
    if len(set(pdfs)) != 5:
        raise SystemExit("Expected five manuscripts")
    paths = [p.relative_to(ROOT).as_posix() for p in pdfs]
    expected = {REPO + "blob/" + edition + "/" + p for p in paths}
    if set(urls) != expected | {REPO + "tree/" + edition}:
        raise SystemExit("Citations do not match the five PDFs and software tree")
    pinned, moving = set(), set()
    for url in urls:
        repository_link(url, pinned, moving, candidate)
    pages = {p.resolve(): check_pdf(p, pinned, moving, candidate, edition) for p in pdfs}

    keys = sorted(pinned)
    objects = subprocess.run(["git", "cat-file", "--batch-check"], cwd=ROOT, check=True,
                             input="".join(s + "\n" for s in keys).encode(),
                             stdout=subprocess.PIPE).stdout.splitlines()
    for key, line in zip(keys, objects, strict=True):
        if line.endswith(b" missing"):
            raise SystemExit(f"Missing Git object {key}. Use a full checkout.")
    print(f"Found {len(pinned)} fixed Git objects and {len(moving)} current repository paths.")

    if not candidate:
        files = ["CITATION.bib", *paths]
        keys = [f"refs/tags/{edition}:{path}" for path in files]
        tagged = subprocess.check_output(["git", "rev-parse", *keys], cwd=ROOT).splitlines()
        local = subprocess.check_output(["git", "hash-object", *files], cwd=ROOT).splitlines()
        if tagged != local:
            raise SystemExit(f"The PDFs or citations differ from {edition}")

    docs = subprocess.check_output(["git", "ls-files", "-z", "--", "*.md"], cwd=ROOT)
    links = 0
    for doc in docs.decode().rstrip("\0").split("\0"):
        source = ROOT / doc
        body = source.read_text(encoding="utf-8")
        for url, n in re.findall(r"\]\(([^) ]+\.pdf)#page=(\d+)\)", body):
            if urlsplit(url).scheme:
                continue
            path = (source.parent / unquote(url)).resolve()
            if path in pages:
                if not 1 <= int(n) <= pages[path]:
                    raise SystemExit(f"Bad PDF page in {doc}: {url}#{n}")
                links += 1
    print(f"Checked {links} local Markdown page references into the five manuscripts.")


if __name__ == "__main__":
    main()
