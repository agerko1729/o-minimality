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

The [GitHub workflow](.github/workflows/manuscripts.yml) runs this command
and `node papers/sharp-periods/checks/check_surface.js` (Node.js 18+).
It checks file identities, both archives, the generated claim
guide, local links, the period index and replay selection, and finite
mathematical tests. It does not install Lean or replay any proofs.
The link checker uses the Git index, so stage new paths before running it.

After a rebuild, run [`python scripts/check_pdfs.py`](scripts/check_pdfs.py)
in a full checkout with `pypdf` 6. It checks internal PDF links, local
page ranges and the existence of linked objects in the Git history.
The workflow omits this optional check and does not rebuild the PDFs.

## Editions

- **21 December 2026, review edition 1.** [Changes and reasons](docs/ReviewResponse.md),
  [checks](docs/receipts/2026-12-21-r1/checks.md) and [citation records](CITATION.bib).
- **21 December 2026, reviewed tree.** [Manuscripts and source](https://github.com/agerko1729/o-minimality/tree/e59218c1977310c9bdafeb4676821e824a471b3b)
  and [internal verification record](docs/AdversarialReview.md).
- **Earlier editions.** [Commit history](https://github.com/agerko1729/o-minimality/commits/main/).
  Historical reviews identify the edition they discuss. The five preprints
  are unsigned and await independent peer review.
