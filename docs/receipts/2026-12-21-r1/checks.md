# Review edition 1 · 21 December 2026

[Manuscripts and review files](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/docs/review-files.sha256) · [Expected Lean export hashes](exports.sha256) · [Claim guide](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/docs/Claims.md) · [Review response](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/docs/ReviewResponse.md)

The [fixed edition](https://github.com/agerko1729/o-minimality/tree/97f7536c49d733b0a0ca1de7361f037f20c716ff)
contains the five PDFs and full sources as checked.

## New Lean proof

The [two targets](../../../papers/sharp-periods/examples/targets.txt) in
[MarkedLogExample](../../../papers/sharp-periods/examples/MarkedLogExample.lean)
specify the cost of the guarded graph and its polynomial zero count. Both require
the stated closed type. The [guide](../../SharpPeriods.md#worked-example-on-the-marked-punctured-line)
identifies the remaining written geometry.

The run used Windows, Lean 4.35.0 at `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`
and lean4export 3.1.0. The new module was compiled directly into a fresh
object directory with `-DautoImplicit=false -DwarningAsError=true` and
`LEAN_NUM_THREADS=2`. The dependencies were available as cached objects.
The root [toolchain](../../../lean-toolchain) and [dependency manifest](../../../lake-manifest.json)
are unchanged. The [supplement driver](../../../scripts/check_extensions.py)
audited the compiled module, exported both targets and checked the stream.

| Check | Outcome |
| --- | --- |
| Compilation and declaration audit | Exit 0. Two closed types, 38 local declarations, 163,451 declarations including dependencies |
| Axioms allowed | `propext`, `Classical.choice`, `Quot.sound` |
| Export | 1,882,592,173 bytes |
| Default kernel | Exit 0, both targets accepted, digest unchanged across replay |
| SHA-256 | `4c7766bee14ef75bee164c586d644e140565478092aedd08b3948b517293011b` |

To reproduce with Lake in a provisioned checkout, start at the repository root.

```sh
python scripts/check_extensions.py example-periods --dry-run --expect-release 2026-12-21-r1
python scripts/check_extensions.py example-periods --replay --expect-release 2026-12-21-r1
```

The default kernel took about 34 minutes. The largest observed peak
working set for its process was 2,939,895,808 bytes, sampled once a
second. This excludes the build, exporter and any concurrent processes.
The direct run created the first baseline for the
[example proof](https://github.com/agerko1729/o-minimality/blob/6d56234be7b832a73257dae7592fc7a6cebff4ee/papers/sharp-periods/examples/MarkedLogExample.lean).
There was no previous digest for this group to compare.

## Rechecked Kneser supplement

The introductory comment of the height lemma now points to §6.2.
We compiled both modules in the [seven-target group](../../../papers/kneser/checks/targets.txt)
from source as above. The declaration audit covered 42 local declarations
and 19,358 including dependencies. Each target is selected by name.
The default kernel accepted the 89,021,901-byte export. The driver then
matched all 64 digits of the earlier digest
`0b8929efe04117c75b8e5c0c6d0a372fb585edb5653a97554ab7d50354b0ac77`.
All commands exited 0. With Lake use
`python scripts/check_extensions.py review-kneser --replay --expect-release e59218c`.

The remaining ten entries in the [export table](exports.sha256) carry
forward [earlier results](../e59218c/exports.sha256) for unchanged
sources. This edition had no fresh end-to-end build of the five main
proofs or replays with Lean4Lean or Nanoda. See
[earlier checks and limits](../e59218c/checks.md).

## Manuscripts and packages

The five PDFs were rebuilt from their TeX sources and the changed pages
inspected. For each PDF the checks found no empty text page or unresolved
double-question-mark reference. Every named destination resolved to a
page in the PDF. All 54 distinct links to fixed revisions of this repository
had a matching object, and the eight project paths linked on `main`
exist in this tree. External destinations and scientific attribution
require separate checks.

With the linked Git history available and `pypdf` installed (6.21.4
in this run), use [`python scripts/check_pdfs.py`](../../../scripts/check_pdfs.py)
to repeat the checks. This also checks the ranges of 45 Markdown page
references into these PDFs. Text extraction can miss glyphs.

| Paper | Pages | Internal links | Named destinations |
| --- | ---: | ---: | ---: |
| Dulac | 30 | 191 | 151 |
| Correspondence maps | 49 | 369 | 259 |
| Kneser | 42 | 259 | 179 |
| Log-Noetherian | 71 | 467 | 355 |
| Algebraic periods | 103 | 480 | 443 |
| **Total** | **295** | **1,766** | **1,387** |

## Finite checks

Run the [edition checker](../../../scripts/check_edition.py) with Python
3.11 or later and Git. The [workflow](../../../.github/workflows/manuscripts.yml)
also runs this command on pull requests and merges to the main branch.

```sh
python scripts/check_edition.py
node papers/sharp-periods/checks/check_surface.js
```

On Windows with Git 2.56.0, Python 3.12.16 and Node.js 24.24.0,
both commands exited 0.

| Check | Outcome |
| --- | --- |
| Files and guides | 31 hashes, generated statement guide, 5,899 local links in 42 documents and 853 top-level period modules |
| Regression tests | 26 passed |
| Period selection | 3,261 modules, 828 entries, 126 named types. Inventory only |
| Kneser ZIP | Matched the manuscript, receipts and 728 source files, including 715 Lean files |
| Correspondence ZIP | Matched all 169 entries, the visible and embedded specification and the quoted predicates |
| LN examples | All eight programs passed |
| Period ledger | 36 rows, 140 call sites, 224 units. All 275 deliberate errors rejected |
| Period examples | Constants, crossing poles, oval counts and surface ranks passed |

The [CI logs](https://github.com/agerko1729/o-minimality/actions/workflows/manuscripts.yml)
identify the checkout tested on Linux. They cover the finite checks only.
