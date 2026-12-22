# Review edition 3

[Five papers](../../../README.md#papers-and-proof-status) · [File inventory](../../review-files.sha256) · [Expected exports](exports.sha256) · [Theorems and commands](../../Claims.md) · [Review response](../../ReviewResponse.md)

The manuscripts and citations are dated 22 December 2026. The [annotated tag](https://github.com/agerko1729/o-minimality/tree/review-2026-12-22-r3) identifies the merge. To see its check record run `git cat-file -p refs/tags/review-2026-12-22-r3`.

## Scope of this edition

New Lean checks were limited to the discrepancy and the new mathematics. The last complete Linux rebuild is [run 51019677502 at 923c1cc](https://github.com/agerko1729/o-minimality/actions/runs/51019677502), with six successful jobs from source. The compact-family digest below supersedes the cached Windows entry in the edition 2 list. The other 12 entries from that list are unchanged. The three new entries are Windows exports. There has been no fresh Linux build of those three groups.

The new modules were compiled against existing dependencies with Lean 4.35.0 on Windows x86-64, compiler revision `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. The correspondence builds used the pinned sources and the corrected private object. The axiom policy allows only `propext`, `Classical.choice` and `Quot.sound`. The [auditor](../../../scripts/AuditAdditions.lean) visits local declarations, including private ones, and their transitive dependencies. It excludes five preexisting final cycle bounds. Lean's kernel replays the exported proof terms with their reachable declarations. The counts in the table refer to the audit, which starts from more names than the export.

## Sphere and plane

| Group | Closed targets | Local declarations | Total visited | Bytes exported | SHA-256 prefix |
| --- | ---: | ---: | ---: | ---: | --- |
| `compact-speissegger` | 3 | 30 | 117,431 | 1,437,475,259 | `e1a8c7fa011f` |
| `lines-speissegger` | 1 | 144 | 117,850 | 1,441,437,794 | `547b964e4f2f` |
| `cyclicity-speissegger` | 3 | 25 | 117,567 | 1,439,032,203 | `30c4e313eb2a` |
| `orientation-speissegger` | 2 | 37 | 39,356 | 274,573,623 | `57fb7bb58a65` |

Each stream satisfied the named-type, body and axiom checks and passed `leanchecker --from-export`. The [receipt](exports.sha256) gives full hashes. The small source-only edit pointing from `SignedQuestion` to `LineProof` was recompiled separately. Both public and private objects matched byte for byte. The [compact export report](../../CompactExport.md) describes the positive and negative cache controls, the two extra names and the Windows reproduction of the Linux stream.

For the singular line-field statement read [`LineQuestion`](../../../papers/speissegger/analytic-lines/LineQuestion.lean). For local vector-field bounds read [`CyclicityQuestion`](../../../papers/speissegger/cyclicity/CyclicityQuestion.lean). These bounds are existential. The extension from Euclidean parameters to compact subsets in manifold charts is a written deduction.

## Other additions

**Dulac maps.** The [six closed endpoint targets](../../../papers/dulac/endpoints/targets.txt) cover the five differential equations and endpoint agreement for two valid initial-value problems. The audit found 35 local declarations and visited 29,872. The official kernel rechecked the module against compiled imports.

**Log-Noetherian structures.** The [generated exponential filtration](../../SharpLN.md#adjoining-exponential-to-a-sharp-base) has one closed target, 14 local declarations and 46,558 visited. It passed the same audit and module recheck. The base must already have sharp cell estimates and only trivial degree-zero sets.

**Tetration.** The [vertex theorem](../../../papers/kneser/README.md#exact-vertex-limit) has one closed target, 18 local declarations and 50,202 declarations visited. The [jet estimates](../../../papers/kneser/README.md#finite-depths-and-perturbed-jets) have three targets, 129 local declarations and 18,803 visited. Both passed the declaration audit and the official kernel recheck of the new module against cached imports. The original standalone comparison and its imported proofs were not replayed here.

**Periods.** [The new analytic and algebraic arguments](../../../papers/sharp-periods/README.md) were typechecked with cached imports and guards on the permitted axioms. The audit found eight closed targets and 191 local declarations, and visited 49,312 declarations. The official kernel rechecked both new modules against compiled imports. These checks are separate from the standard-library-only arithmetic replay. The explicit bound of 107 still needs the full curve argument. The checks of the old cover schedule moved under [edition1](../../../papers/sharp-periods/checks/edition1/). Their own regression tests ran once to check the move. Ordinary checks select only the 630-iteration schedule.

## Manuscripts and automation

All five PDFs were typeset and both submission archives synchronized with their manuscripts. [CI](../../../.github/workflows/manuscripts.yml) checks the candidate PDFs, citations, source inventories and local links. On the edition tag it verifies links against the actual Git objects and compares the five PDF files and citation file with that tag. The [oval workflow](../../../.github/workflows/oval.yml) checks the conditional arithmetic when its sources or shared checkers change.

The [module driver](../../../scripts/check_modules.py) supplies short Lake commands for repeating the module checks. Its configuration, audit and recheck steps were also exercised on temporary miniature projects with one and two modules. The original checks of the mathematical modules used the pinned imports directly.

The [full headline workflow](../../../.github/workflows/headlines.yml) runs on future edition tags and is also available manually. This edition is excluded from the full run to respect the request to check only affected results. For an independent rebuild of a selection or of everything in that workflow see [the build guide](../../HeadlineBuild.md).
