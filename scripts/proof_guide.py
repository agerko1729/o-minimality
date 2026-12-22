"""Regenerate docs/Claims.md from claims.json, the target lists and the export receipt."""
import argparse
import ast
import json
import re

import check_extensions as checks
import check_modules

DOCS = checks.ROOT / "docs"
PAGE = DOCS / "Claims.md"

INTRO = """# Which proof should I check?

To build and replay all five, run `python scripts/check_headlines.py` at the root. See [requirements, paper selection and fresh builds](HeadlineBuild.md).

For each paper, choose a statement below. For the endpoint comparison, finite height, vertex limit, generated exponential filtration, Rolle leaves and Legendre oval, use the [individual replay commands](#individual-replay-commands).

Each link opens a formal statement or a guide to its archive entry. Commands for the other results are listed under [supplement commands](#supplement-commands) and [root and standalone commands](#root-and-standalone-commands). The [review response](ReviewResponse.md) lists the main written deductions.

- A build compiles the selected imports. An audit checks declarations and axioms. A replay submits proof terms to a kernel.
- A **name** selects a theorem. A **named type** also requires the exact constant shown, with no arguments or universe parameters. Its definition can still change. A matching export digest protects the bytes of the reachable proof and statement dependencies against such drift relative to the selected receipt.
- The two **standalone** comparisons additionally compile specifications in isolation and compare definitions. None of these tests establishes that a specification translates a paper or a historical question correctly.

`lake build` selects four root libraries. It omits both standalone comparisons and the main period theorem. The supplement driver also omits the standalone comparisons and the two root audits.
"""


def project_targets():
    k = checks.ROOT / "papers/kneser/checks/checked.json"
    k_targets = json.loads(k.read_text(encoding="utf-8"))["literal_proposition_types"]
    anc = checks.ROOT / "papers/speissegger/anc"
    pairs = json.loads((anc.parent / "lean/final-pairs.json").read_text(encoding="utf-8"))
    # The standalone script expects to run inside the extracted directory.
    # Read its two literal additions without importing or executing it.
    for node in ast.parse((anc / "check_methods.py").read_text(encoding="utf-8")).body:
        if (isinstance(node, ast.Assign) and isinstance(node.value, ast.Dict)
                and getattr(node.targets[0], "id", "") in ("extra_pairs", "method_pairs")):
            pairs.update({"Speissegger." + n: "Speissegger." + t
                          for n, t in ast.literal_eval(node.value).items()})
    return {
        "standalone-kneser": k_targets,
        "standalone-sphere": pairs,
        "root-dulac": checks.read_targets(DOCS / "targets.txt"),
        "root-ln": checks.read_targets(DOCS / "sharp-ln-targets.txt"),
    }


def render():
    data = json.loads((DOCS / "claims.json").read_text(encoding="utf-8"))
    names = {g: checks.read_targets(checks.ROOT / checks.target_file(g)) for g in checks.GROUPS}
    hashes = checks.expected_exports(checks.CURRENT, names)
    entries = {mod: checks.read_targets(checks.ROOT / "papers" / folder / "targets.txt")
               for mod, folder in check_modules.LOCAL.items()}
    projects = project_targets()
    blocks = [INTRO.rstrip()]
    for title, claims in data["papers"].items():
        blocks.append("## " + title)
        for item in claims:
            group, name = item["run"], item["name"]
            code = f"`{name}`" if " " not in name else name
            row = f"**{item['result']}**\n\n[{code}]({item['link']})"
            if group in names:
                typ = names[group][name]
                row += f" · [`{group}`](#supplement-commands) · "
                row += f"named type `{typ}`" if typ else "name"
            elif group in entries:
                typ = entries[group][name]
                if not typ:
                    raise ValueError(f"Missing named type for {name}")
                row += f" · [`{group}`](#individual-replay-commands) · named type `{typ}`"
            else:
                typ = projects[group][name]
                if group not in data["runs"] or typ != item.get("type"):
                    raise ValueError(f"Check the run and type for {name}")
                row += f" · [`{group}`](#{group}) · "
                row += f"isolated type `{typ}`" if typ else "name"
            blocks.extend([row, item["limit"]])

    blocks.append("## Individual replay commands")
    blocks.append("Run any one of these commands at the root. Each checks the "
                  "theorem types, audits the axioms and replays the reachable proofs "
                  "with Lean’s kernel. See [requirements and faster checks](HeadlineBuild.md#rechecking-individual-supplements).")
    blocks.append("\n".join(["| Command | Targets |", "| --- | --- |", *[
        f"| `python scripts/check_modules.py {mod} --replay` | "
        f"[{len(entries[mod])}](../papers/{folder}/targets.txt) |"
        for mod, folder in check_modules.LOCAL.items()]]))
    blocks.append("## Supplement commands")
    blocks.append(
        "Run at the repository root with Python 3.11+, the [pinned Lean compiler](../lean-toolchain) "
        "and [Lake packages](../lake-manifest.json). Use a group from the table for `GROUP`."
    )
    blocks.append("""```sh
python scripts/check_extensions.py GROUP --dry-run --expect-release
python scripts/check_extensions.py GROUP --replay --expect-release
```""")
    blocks.append(
        "The dry run lists omissions and the expected digest without fetching packages. "
        "Replay uses `leanexport` and `leanchecker`. Instead of `--replay`, "
        "`--three-kernels` also requires compatible `lean4lean` and `nanoda_bin`. "
        "Without either replay flag the driver builds and audits only."
    )
    blocks.append(
        f"The [default baseline](receipts/{checks.CURRENT}/exports.sha256) identifies each "
        "expected `.lake/GROUP.ndjson`. "
        f"The [edition record](receipts/{checks.CURRENT}/checks.md) distinguishes fresh "
        "replays from inherited results. Omit `--expect-release` to test kernel acceptance "
        "without requiring byte identity. See [how to use the two historical period receipts](Extensions.md#choosing-a-baseline)."
    )
    table = ["| Group | Import | Named types / targets | Digest prefix |",
             "| --- | --- | ---: | --- |"]
    for group in sorted(names):
        selected = names[group]
        n = sum(typ is not None for typ in selected.values())
        manifest = "../" + checks.target_file(group).as_posix()
        table.append(f"| `{group}` | `{checks.module(group)}` | [{n} / {len(selected)}]({manifest}) | `{hashes[group][:12]}` |")
    blocks.append("\n".join(table))
    blocks.append(
        "Numbers count manifest entries. A single entry can bundle many theorems. "
        "`original-supplements` (alias `all`) selects six groups. `reviews` selects five. "
        "Run `example-periods`, `compact-speissegger`, `lines-speissegger`, `cyclicity-speissegger` and `orientation-speissegger` separately. "
        "See the [compact export diagnosis](CompactExport.md) if a cached build fails. "
        "The [period subset](../scripts/check_period_subset.py) "
        "checks its selection and import inventory by default. Use "
        "`python -m scripts.check_period_subset --replay` to submit its separate export to Lean and Lean4Lean."
    )
    blocks.append("## Root and standalone commands")
    for ident, run in data["runs"].items():
        blocks.extend(["### " + ident, run["compare"], run["note"],
                       f"[Setup and replay]({run['guide']}) · [Recorded checks and digests]({run['receipt']})"])
        receipt = (DOCS / run["receipt"].split("#")[0]).read_text(encoding="utf-8")
        for label, digest in run["exports"].items():
            if not re.fullmatch(r"[a-f0-9]{64}", digest) or digest not in receipt:
                raise ValueError(f"Missing {label} digest in {run['receipt']}")
            blocks.append(f"{label} SHA-256  `{digest}`")
        commands = run["commands"]
        if run["directory"] != ".":
            commands = ["cd " + run["directory"], *commands]
        blocks.append("```sh\n" + "\n".join(commands) + "\n```")
    blocks.append("To maintain this page edit [the claim list](claims.json) and run "
                  "[`python scripts/proof_guide.py`](../scripts/proof_guide.py).")
    return "\n\n".join(blocks) + "\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="Fail if the guide is stale")
    options = parser.parse_args()
    text = render()
    if options.check:
        if PAGE.read_text(encoding="utf-8") != text:
            raise SystemExit("Run python scripts/proof_guide.py to refresh docs/Claims.md")
    else:
        PAGE.write_text(text, encoding="utf-8", newline="\n")
