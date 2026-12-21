"""Check local Markdown links and the period module index with Python 3.11+.

Reads working files named in the Git index. Stage new paths before running.
Recognizes the repository's inline links, reference definitions, headings
and named HTML anchors. External URLs and PDF page numbers are out of scope.
"""
from pathlib import Path, PurePosixPath
import posixpath
import re
import subprocess
import sys
from urllib.parse import unquote, urlsplit

ROOT = Path(__file__).resolve().parents[1]
FORMAL = "papers/sharp-periods/formal/"
GUIDES = FORMAL + "guides/"
INDEX = GUIDES + "modules.md"

LINK = re.compile(
    r"""(?:\]\(\s*|^ {0,3}\[[^\]\n]+\]:\s*|\b(?:href|src)=["'])(<[^>]+>|[^\s)"'<>]+)""",
    re.MULTILINE,
)
ENTRY = re.compile(
    r'<a name="(period\w+)"></a>\s*<details>\s*'
    r'<summary>.+?<code>(Period\w+)</code></summary>\s*'
    r'\[Lean source\]\(([^)]+)\)'
)
NOTE = re.compile(
    r"<summary>[^<]*<code>(Period\w+)</code></summary>\s*\[Lean source\][^\n]*\n"
    r"([\s\S]*?)</details>"
)


def anchors(body):
    names = re.findall(r"""<a\s+(?:name|id)=["']([^"']+)["']""", body)
    headings = set()
    for heading in re.findall(r"^#{1,6} +(.+)", body, re.MULTILINE):
        text = re.sub(r"<[^>]+>|\]\([^)]+\)", "", heading).strip().lower()
        base = re.sub(r"[^\w -]", "", text).replace(" ", "-")
        slug = base
        i = 0
        while slug in headings:
            i += 1
            slug = f"{base}-{i}"
        headings.add(slug)
    return names + sorted(headings)


def check_links(files, docs, errors):
    tags = {}
    for path, body in docs.items():
        names = anchors(body)
        tags[path] = set(names)
        if len(names) != len(tags[path]):
            errors.append(f"Repeated anchor in {path}")

    dirs = {str(d) for p in files for d in PurePosixPath(p).parents}
    count = 0
    for path, body in docs.items():
        for match in LINK.finditer(body):
            url = urlsplit(match[1].strip("<>"))
            if url.scheme or url.netloc:
                continue
            count += 1
            target = path
            if url.path:
                target = posixpath.normpath(
                    posixpath.join(posixpath.dirname(path), unquote(url.path))
                ).lstrip("/") or "."
            fragment = unquote(url.fragment)
            if target in dirs and fragment:
                target = posixpath.normpath(target + "/README.md")
            valid = target in dirs or (target in files and (ROOT / target).is_file())
            if valid and fragment and target in tags:
                valid = fragment in tags[target]
            elif valid and fragment and target.endswith(".lean"):
                span = re.fullmatch(r"L(\d+)(?:-L(\d+))?", fragment)
                lines = len((ROOT / target).read_bytes().splitlines())
                valid = span and 1 <= int(span[1]) <= int(span[2] or span[1]) <= lines
            if not valid:
                line = body.count("\n", 0, match.start()) + 1
                errors.append(f"{path} line {line} has an invalid link to {match[1]}")
    return count


def check_notes(files, body, path, errors):
    """Reject empty explanations and mismatched file names, even for existing files."""
    entries = NOTE.findall(body)
    if len(entries) != body.count("</details>"):
        errors.append(f"Unreadable note or missing source in {path}")
    for name, note in entries:
        explanation = re.sub(r"<!--[\s\S]*?-->|<[^<>]+>|\[[^\]]*\]\([^)]*\)", "", note)
        if not re.search(r"\w", explanation):
            errors.append(f"Empty explanation for {name} in {path}")
        for label, url in re.findall(r"\[\x60?(\w+(?:\.lean)?)\x60?\]\(([^()]+\.lean)(?:#[^)]*)?\)", note):
            stem = label.removesuffix(".lean")
            named_file = f"{FORMAL}{name}/{stem}.lean"
            if (named_file in files or label.endswith(".lean")) and PurePosixPath(url).stem != stem:
                errors.append(f"{name} links {label} to {url} in {path}")


def check_modules(files, docs, errors):
    sources = {PurePosixPath(p).stem for p in files
               if re.fullmatch(FORMAL + r"Period\w+\.lean", p)}
    expected = {name: f"../{name}.lean" for name in sources}
    for path, body in docs.items():
        if re.match(FORMAL + r"Period[^/]+/(?:.*/)?README(?:\..+)?$", path, re.IGNORECASE):
            errors.append(f"Move {path} into a topic guide")
        if not path.startswith(GUIDES) or path == INDEX:
            continue
        check_notes(files, body, path, errors)
        entries = ENTRY.findall(body)
        sections = re.findall(r'<a name="(period\w+)-[^"]+"></a>\s*<details>', body)
        if (not entries or len(entries) + len(sections) != body.count("<details>")
                or body.count("<details>") != body.count("</details>")):
            errors.append(f"Missing or malformed module entries in {path}")
        for anchor, name, source in entries:
            if anchor != name.lower() or source != f"../{name}.lean" or expected.get(name) != source:
                errors.append(f"Duplicate or invalid entry for {name} in {path}")
            expected[name] = f"{path.removeprefix(GUIDES)}#{anchor}"
        if set(sections) - {anchor for anchor, _, _ in entries}:
            errors.append(f"Subsection without a module entry in {path}")

    if INDEX not in docs:
        errors.append(f"Missing {INDEX}")
        return 0
    entries = re.findall(r"^- \[(Period\w+)\]\(([^)]+)\)", docs[INDEX], re.MULTILINE)
    if entries != sorted(entries):
        errors.append(f"Alphabetize the modules in {INDEX}")
    for name, url in entries:
        target = expected.pop(name, None)
        if target is None:
            errors.append(f"Duplicate or unknown module {name} in {INDEX}")
        elif url != target:
            errors.append(f"{name} in {INDEX} should link to {target}")
    if expected:
        errors.append(f"Missing from {INDEX} " + ", ".join(sorted(expected)))
    return len(sources)


def main():
    tracked = subprocess.check_output(["git", "ls-files", "-z"], cwd=ROOT)
    files = set(tracked.decode("utf-8").rstrip("\0").split("\0"))
    docs = {}
    for path in sorted(files):
        if path.lower().endswith(".md") or PurePosixPath(path).name.lower().startswith("readme"):
            body = (ROOT / path).read_text(encoding="utf-8")
            # Ignore fenced examples while preserving line numbers.
            docs[path] = re.sub(r"(?ms)^(`{3,}|~{3,}).*?^\1 *$",
                                lambda m: "\n" * m[0].count("\n"), body)
    errors = []
    links = check_links(files, docs, errors)
    modules = check_modules(files, docs, errors)
    if errors:
        sys.exit("\n".join(errors))
    print(f"Checked {links} local links in {len(docs)} documents and {modules} period modules.")


if __name__ == "__main__":
    main()
