"""Check the five PDFs offline. Requires pypdf 6 and the linked Git history."""
from pathlib import Path
import re
import subprocess
from urllib.parse import unquote, urlsplit

from pypdf import PdfReader

ROOT = Path(__file__).resolve().parents[1]
REPO = "https://github.com/agerko1729/o-minimality/"


def repository_link(url, pinned, moving):
    if not url.startswith(REPO):
        return
    parts = unquote(urlsplit(url[len(REPO):]).path).split("/")
    if parts[0] not in ("tree", "blob"):
        return
    revision, path = parts[1], "/".join(parts[2:])
    if revision == "main":
        if not (ROOT / path).exists():
            raise SystemExit(f"Missing current path {url}")
        moving.add(path)
    elif re.fullmatch("[0-9a-f]{40}", revision):
        pinned.add(f"{revision}:{path}")
    else:
        raise SystemExit(f"Unrecognized Git revision in {url}")


def check_pdf(path, pinned, moving):
    pdf = PdfReader(path)
    names = pdf.named_destinations
    count = len(pdf.pages)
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
            repository_link(action.get("/URI", ""), pinned, moving)
    print(f"{path.parent.name}  {count} pages, {links} internal links, {len(names)} destinations")
    return count


def main():
    receipt = (ROOT / "docs" / "review-files.sha256").read_text(encoding="ascii")
    pdfs = [ROOT / line.split("  ")[1] for line in receipt.splitlines() if line.endswith(".pdf")]
    if len(set(pdfs)) != 5:
        raise SystemExit("Expected five manuscripts")
    pinned, moving = set(), set()
    pages = {p.resolve(): check_pdf(p, pinned, moving) for p in pdfs}

    keys = sorted(pinned)
    objects = subprocess.run(["git", "cat-file", "--batch-check"], cwd=ROOT, check=True,
                             input="".join(s + "\n" for s in keys).encode(),
                             stdout=subprocess.PIPE).stdout.splitlines()
    for key, line in zip(keys, objects, strict=True):
        if line.endswith(b" missing"):
            raise SystemExit(f"Missing Git object {key}. Use a full checkout.")
    print(f"Found {len(pinned)} fixed Git objects and {len(moving)} current repository paths.")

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
