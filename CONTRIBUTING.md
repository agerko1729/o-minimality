# Corrections and verification

[Open an issue](https://github.com/agerko1729/o-minimality/issues/new) with
the paper title, commit or edition, and the theorem, page or Lean declaration
at issue. Include a counterexample or proposed wording when possible.
For attribution corrections, give a source and the relevant page or result.
For a failed check, include the group, tool versions, baseline and error message.

## Before submitting a change

- If a statement changes, describe the old and new hypotheses and conclusions.
  Identify the definitions it uses and any written deductions. Keep original
  source notices, comparison specifications and historical receipts intact.
- For a paper edit, rebuild the PDF as described in its guide. Check the
  page references and inspect the changed pages. For Kneser and
  correspondence maps, refresh `main.tex` inside the submission ZIP.
  The correspondence abstract also appears in `metadata.txt`.
- Update the [claim list](docs/claims.json) and run
  `python scripts/proof_guide.py` when a claim or a command changes.
  For new proofs, use the relevant [verification command](docs/Claims.md).
  Compare the statement and its dependencies before accepting a new digest.
- Date any new receipt and include the targets, tool versions, outcome,
  cache use and limits of the run. Update the [active file hashes](docs/review-files.sha256)
  for changed files, and use [versioned export receipts](docs/Extensions.md#choosing-a-baseline)
  for changed proof streams. Preserve the earlier checks so readers can
  reproduce an earlier edition.

## Checks from a fresh checkout

With Git and Python 3.11 or later, run this from the repository root.

```sh
python scripts/check_edition.py
```

The [GitHub workflow](.github/workflows/manuscripts.yml) checks file identities,
both archives, the generated claim guide, local links, the period index and
finite tests of the current mathematics. Stage new paths before running the
link checker. The [edition 1 cover schedule](papers/sharp-periods/checks/edition1/cover_schedule.txt)
and its tests are separate.

Use [`python scripts/check_pdfs.py --candidate`](scripts/check_pdfs.py)
before publishing an edition. In a full Git checkout with `pypdf` 6 the
script checks each first-page contact and edition link, internal destinations,
local page ranges and historical Git objects. On a tag, the workflow passes
`--tag TAG` and compares the five PDFs and citations with their tagged files.
It checks the committed PDFs without typesetting them.

To amend a single paper between tagged editions, commit the proof and guide
first. In the next commit, link the PDF's first page to that proof commit
and include the updated TeX and PDF. Then cite the full manuscript commit
hash in `CITATION.bib`. Preserve these commits when merging. The checker
verifies the proof inputs, manuscript files and unchanged citations.

When the counting argument or its tools change, the [oval workflow](.github/workflows/oval.yml)
replays the conditional arithmetic. For the full geometric theorem, run
`python scripts/check_modules.py OvalBound --replay`. See the [headline build guide](docs/HeadlineBuild.md)
for the edition jobs and the local driver.

## Editions

The [citation records](CITATION.bib) identify the papers. See the
[technical review response](docs/ReviewResponse.md) and
[verification record](docs/receipts/2026-12-22-r3/checks.md).
Historical editions and internal AI assessments remain accessible through
[Git history](https://github.com/agerko1729/o-minimality/commits/main/).
