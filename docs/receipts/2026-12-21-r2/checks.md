# Review edition 2

[Edition files](https://github.com/agerko1729/o-minimality/blob/review-2026-12-21-r2/docs/review-files.sha256) · [Expected supplement digests](exports.sha256) · [Claims and limits](../../Claims.md) · [How to rebuild](../../HeadlineBuild.md)

The manuscripts are dated 21 December 2026. Verification continued on 22 December. The [GitHub jobs](https://github.com/agerko1729/o-minimality/actions) identify the commits they check. Keep a fresh build, a replay of an existing proof term and a mathematical reading of the specification separate.

For the final outcomes at the merge commit, including the Linux run and
additional kernel replays, see the annotation on the
[edition tag](https://github.com/agerko1729/o-minimality/tree/review-2026-12-21-r2).
In a clone with the tag, display this permanent record with

~~~sh
git cat-file -p refs/tags/review-2026-12-21-r2
~~~

[Pull request 7](https://github.com/agerko1729/o-minimality/pull/7) links the CI runs.
The annotation records checks completed after the source commit without changing its bytes.

See the [compact export diagnosis](../../CompactExport.md) for the cause of the difference between the two builds. The historical digest below belongs to the cached build.

## Local checks

The compiler was Lean 4.35.0 on x86-64 Windows, source revision `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. The SHA-256 of `leanchecker.exe` was `9ef6baeb28d5e28897d5ed6dddd60ff81e511d97374013ece435dff38e9e0137`.

**Compact analytic families.** The three [modules](../../../papers/speissegger/compact/) compiled using existing project and dependency builds at the pinned revisions. The standalone Dulac and Wilkie source files were checked against `add2524`. The declaration audit, repeated with the extended auditor for the relocated modules, found 30 local declarations and visited 117,433 including dependencies. The export contains all three [proofs with the specified types](../../../papers/speissegger/compact/targets.txt), with only `propext`, `Classical.choice` and `Quot.sound` allowed. Lean’s kernel accepted the 1,437,477,302-byte stream. See `compact-speissegger` in the [hash list](exports.sha256).

**Oval arithmetic.** [Four closed targets](../../../papers/sharp-periods/oval/targets.txt) compiled using only the standard distribution. The audit found 97 local declarations and visited 3,091 including dependencies. Lean accepted the 12,719,329-byte export with SHA-256 `c7bc708294243a24fde3ea74cea6a5c72f22236252f49d69e6d81acbbe27c7f3`. The [Linux run](https://github.com/agerko1729/o-minimality/actions/runs/51018329950) matched this digest. The explicit upper bound is conditional on the geometric and analytic estimates in `LegendreOval.Inputs`.

**Existing proofs.** A comparison of the Git blobs of the 7,681 tracked Lean files at `ea4afbb`, accounting for the two relocated saddle files, found changes only to the script that audits supplementary declarations. The source inventories for the two standalone projects are checked against the original bundles. The twelve existing expected supplementary digests are copied from [edition 1](../2026-12-21-r1/exports.sha256). The new compact-family digest is separate. Publishing an expected digest does not mean the corresponding check was repeated.

## Manuscripts and packages

All five papers were typeset and their PDF links checked. Both submission ZIPs were refreshed. The [finite checks](../../../scripts/check_edition.py) cover the edition file hashes, equality of the two endpoint tables, statement guide, local documentation, source inventories, numerical examples and regression tests. The [Node calculation](https://github.com/agerko1729/o-minimality/blob/review-2026-12-21-r2/papers/sharp-periods/checks/check_surface.js) checks the surface ranks. The two period schedules rejected 22 and 275 deliberate changes respectively. All 818 period guide entries and four example anchors have their own links. The six guides contain 67,104 whitespace-separated words, compared with 162,564 at the reviewed revision.

## Fresh builds

The [manual Linux workflow](https://github.com/agerko1729/o-minimality/actions/workflows/headlines.yml) checks the papers in separate fresh checkouts. On a successful job its last step prints the tested commit, commands, target count and SHA-256 of each new export. All jobs must pass on the same revision to count as one complete build. The regular CI jobs check the finite tests and the conditional oval arithmetic only.
