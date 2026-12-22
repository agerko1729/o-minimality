"""Check the five PDFs offline. Requires pypdf 6 and the linked Git history.

A collective edition pins all six citations to a tag. To amend one paper,
commit its proofs, then commit the PDF and TeX linking to that proof commit.
Use the full PDF commit hash in the paper's citation in a subsequent commit.
The other citations stay pinned. Preserve all three commits when merging.
"""
import argparse
from pathlib import Path
import re
import subprocess
from typing import NamedTuple
from urllib.parse import unquote, urlsplit

ROOT = Path(__file__).resolve().parents[1]
REPO = "https://github.com/agerko1729/o-minimality/"
TAG = r"review-\d{4}-\d{2}-\d{2}-r\d+"
SHA = r"[0-9a-f]{40}"
# Paper libraries housed at repository root, outside papers/<name>.
LIBRARIES = {"dulac": ("DulacOmin", "Wilkie"), "sharp-ln": ("SharpLN", "SharpPfaffian"),
             "sharp-periods": ("SharpPeriods",)}


class Citation(NamedTuple):
    ref: str
    url: str
    entry: str


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT, encoding="utf-8")


def citation_records(bib, paths):
    """Index the project's six BibTeX entries by path, with '' for software."""
    records = {}
    keys = set()
    for record in re.split(r"(?m)(?=^@)", bib.strip()):
        if not record:
            continue
        key = re.match(r"@\w+\{([^,\s]+),", record)
        urls = re.findall(r"(?i)\burl\s*=\s*\{([^}]+)\}", record)
        if not key or key[1] in keys or len(urls) != 1:
            raise SystemExit("Expected a unique citation key and one URL in each record")
        keys.add(key[1])
        url = urls[0]
        if url.startswith(REPO + "tree/"):
            rev, path = url[len(REPO + "tree/"):], ""
            if not re.fullmatch(TAG, rev):
                raise SystemExit(f"Software citation must name a fixed edition tag: {url}")
        elif url.startswith(REPO + "blob/"):
            rev, _, path = url[len(REPO + "blob/"):].partition("/")
            if path not in paths or not re.fullmatch(f"{TAG}|{SHA}", rev):
                raise SystemExit(f"Invalid manuscript citation: {url}")
        else:
            raise SystemExit(f"Invalid repository citation: {url}")
        if path in records:
            raise SystemExit(f"Duplicate citation for {path or 'software'}")
        records[path] = Citation(rev, url, record.strip())
    if set(records) != {"", *paths}:
        raise SystemExit("Expected five paper citations and the software tree")
    return records


def match_files(ref, paths):
    committed = git("rev-parse", *(f"{ref}:{p}" for p in paths)).splitlines()
    local = git("hash-object", *paths).splitlines()
    for path, expected, actual in zip(paths, committed, local, strict=True):
        if expected != actual:
            raise SystemExit(f"{path} differs from {ref}")


def proof_parent(base, revision, path):
    chain = git("rev-list", "--parents", "-n1", revision).split()
    if len(chain) != 2 or chain[0] != revision:
        raise SystemExit(f"{path} needs a PDF commit with a single proof parent")
    parent = chain[1]
    for a, b in ((base, parent), (revision, "HEAD")):
        if subprocess.run(["git", "merge-base", "--is-ancestor", a, b], cwd=ROOT).returncode:
            raise SystemExit(f"{a} must be an ancestor of {b}")
    # Check both the published manuscript and the checkout. A later revert
    # must not hide a proof change in the published manuscript commit.
    paper = Path(path).parent
    inputs = ("lean-toolchain", "lakefile.toml", "lake-manifest.json")
    local = [f":(glob){paper.as_posix()}/**/{p}" for p in ("*.lean", "targets.txt", *inputs)]
    for name in LIBRARIES.get(paper.name, ()):
        local.extend([name + ".lean", f":(glob){name}/**/*.lean"])
    for later in ([revision], []):
        changed = git("diff", "--name-only", parent, *later, "--", *local, *inputs)
        if changed:
            raise SystemExit(f"Proof inputs differ from {parent}: {changed.splitlines()[0]}")
    return parent


def check_citations(papers, tag=None, candidate=False):
    """Return required proof revisions, publication URLs and any candidate tag."""
    bib = (ROOT / "CITATION.bib").read_text(encoding="utf-8")
    records = citation_records(bib, papers)
    edition = records[""].ref
    urls = [r.url for r in records.values()]
    amended = {p: r.ref for p, r in records.items() if r.ref != edition}
    if any(not re.fullmatch(SHA, r) for r in amended.values()):
        raise SystemExit("All tagged papers must use the software edition")
    if tag and (tag != edition or amended):
        raise SystemExit(f"All six citations must point to {tag}")

    base = f"refs/tags/{edition}"
    proofs = dict.fromkeys(papers, edition)
    if candidate and not amended:
        print(f"Checking {edition} against checkout files. Tag not verified.")
        return proofs, urls, edition
    if not amended:
        match_files(base, ["CITATION.bib", *papers])
    else:
        # Even --candidate must verify published SHA citations and the base tag.
        original = citation_records(git("show", f"{base}:CITATION.bib"), papers)
        unchanged = [p for p in papers if p not in amended]
        for path in ["", *unchanged]:
            if records[path] != original[path]:
                raise SystemExit(f"Citation for {path or 'software'} differs from {edition}")
        if unchanged:
            match_files(base, unchanged)
        for path, rev in amended.items():
            proofs[path] = proof_parent(base, rev, path)
            match_files(rev, [path, papers[path]])
            print(f"{path}  manuscript {rev}, proofs {proofs[path]}")
    return proofs, urls, None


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
    elif re.fullmatch(SHA, revision):
        pinned.add(f"{revision}:{path}")
    elif re.fullmatch(TAG, revision):
        pinned.add(f"refs/tags/{revision}:{path}")
    else:
        raise SystemExit(f"Unrecognized Git revision in {url}")


def check_pdf(path, pinned, moving, candidate, edition):
    from pypdf import PdfReader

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
    receipt = (ROOT / "docs" / "review-files.sha256").read_text(encoding="ascii")
    files = [line.split("  ")[1] for line in receipt.splitlines()]
    tex = {Path(p).parent: p for p in files if p.endswith(".tex")}
    papers = {p: tex[Path(p).parent] for p in files if p.endswith(".pdf")}
    if len(papers) != 5 or len(set(papers.values())) != 5:
        raise SystemExit("Expected five manuscripts and their TeX sources")
    proofs, urls, candidate = check_citations(papers, opts.tag, opts.candidate)
    pinned, moving = set(), set()
    for url in urls:
        repository_link(url, pinned, moving, candidate)
    pages = {(ROOT / p).resolve(): check_pdf(ROOT / p, pinned, moving, candidate, proofs[p])
             for p in papers}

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
