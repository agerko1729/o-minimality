# Verification at `e59218c`

Extract from the [21 December internal AI assessment](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/docs/AdversarialReview.md). The figures and commands concern that tree.

## New Lean checks

Each group has its own target list and export. The audit visits all declarations of the new modules, including private proofs, and the dependencies of both these declarations and the listed theorems. A two-column entry requires the indicated literal closed theorem type. A one-column entry requires a theorem body. It has no independent statement comparison.

| Group and target list | Lean source | Targets | Declarations in new modules | Visited including dependencies |
| --- | --- | ---: | ---: | ---: |
| [`review-dulac`](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/dulac/checks/targets.txt) | [DisconnectedReturn](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/dulac/checks/DisconnectedReturn.lean) | 21 | 118 | 112,578 |
| [`review-speissegger`](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/speissegger/checks/targets.txt) | [AnalyticWindow](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/speissegger/checks/AnalyticWindow.lean) | 3 | 10 | 27,175 |
| [`review-kneser`](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/kneser/checks/targets.txt) | [Simultaneous](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/kneser/checks/Simultaneous.lean) | 7 | 42 | 19,358 |
| [`review-sharp-ln`](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-ln/checks/targets.txt) | [MixedRows](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-ln/checks/MixedRows.lean) | 3 | 76 | 68,711 |
| [`review-sharp-periods`](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/checks/targets.txt) | [ScopeCheck](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/checks/ScopeCheck.lean) | 4 | 19 | 163,730 |

The last group explicitly includes the original theorem `SharpPeriods.theorem11` with closed type `SharpPeriods.Theorem11`. The other three targets check the elliptic example, including positivity for a nonempty example. Counts of visited declarations overlap between groups.

**Results.** All 38 target bodies were present, including 37 additions. Three target types were checked literally. The declaration audit and independent stream check found no axioms beyond `propext`, `Classical.choice` and `Quot.sound`. Lean's kernel and `lean4lean` accepted all five final exports. A third checker, `con-ron --verified`, accepted the correspondence and Kneser exports. Optional attempts on the two LN exports (the older LN-exponential proof and the mixed-row supplement) stopped under memory pressure without a verdict. The [digests](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/docs/review-exports.sha256) were unchanged across the successful checks.

We also tested the audit on a deliberately incorrect literal type that was definitionally equal to the advertised type, a missing target, a definition in place of a theorem and an unused private axiom. It rejected all four. All 18 regression tests passed. They include altered proof bytes, an unexpected axiom, a theorem with a missing body and an incorrect or open theorem type.

## Earlier proofs checked again

The original target lists give additional protection against mistaking a modified statement for the one previously checked. The fresh exports below reproduced the historical SHA-256 values. Paths and older records are linked. Lean’s kernel and `lean4lean` accepted the corresponding streams.

| Original project or supplement | Targets | Record |
| --- | ---: | --- |
| Dulac and Wilkie | 38 | [Root audit](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/docs/Verification.md). It visited 118,198 declarations, including 10,519 in 384 project modules. |
| LN with unrestricted exponential | 110 | [Root audit](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/docs/SharpLN.md#reproduce-the-checks). It visited 75,574 declarations, including 12,068 in 602 project modules. |
| Quantitative Pfaffian theorem | 95 | [Target list](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/docs/pfaffian-targets.txt) and [export](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/docs/pfaffian-export.sha256) |
| Preliminary period estimates | 12 | [Target list](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/docs/period-targets.txt) and [supplement exports](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/docs/extension-exports.sha256) |
| Kneser identification | 1 | [Target list](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/kneser/formal/targets.txt) and [supplement exports](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/docs/extension-exports.sha256) |
| Scalar Pfaffian charges | 13 | [Target list](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-ln/formal/targets.txt) and [supplement exports](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/docs/extension-exports.sha256) |
| Joint correspondence results | 19 | [Target list](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/speissegger/formal/targets.txt) and [supplement exports](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/docs/extension-exports.sha256) |

In the last row a shared cache initially gave a different export. Two private object files differed between builds. Recompiling `Speissegger.Scalar.Split` and `Speissegger.Subanalytic.Scales` from the pinned sources reproduced the objects in the clean build. With those objects, the 19-target audit again visited 119,444 declarations and the export matched the release.

**Independent statements.** For [Kneser](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/kneser/lean/PROOF.md), both statement and proof exports matched the original digests. The comparison checked 17 closed types and 49 proof targets, including the definitions of the challenge. Altering the shift or the interpretation of analytic symbols failed the comparison. Windows Application Control blocked Nanoda with error 4551, so the original three-kernel script did not issue a fresh receipt. Lean, `lean4lean` and a separate verified `con-ron` run accepted the same proof bytes. The release receipts remain unchanged.

For the [correspondence archive](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/speissegger/verification.txt), the isolated statement build excluded the research dependencies. Its 94,704,324-byte export was an identical prefix of the 1,471,131,090-byte proof export. Both digests matched the archive. Lake recursively compared 39 closed types and all primitives and checked the axiom dependencies of 105 theorems. Six alterations to the statements failed the comparison. Lean’s kernel, `lean4lean` and `con-ron --verified` accepted the same proof bytes.

### Large period supplement

The four-target review group above replays [the closed main theorem](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/PeriodTheorem11.lean) and three elliptic results. The table below concerns the earlier [847-target manifest](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/targets.txt). Its later entries include groups of many theorems. Counting each group as a single theorem exaggerates the fraction of the mathematics revisited.

| Scope | December 20 [full record](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/docs/SharpPeriods.md#results-on-20-december-2026) | December 21 selection |
| --- | ---: | ---: |
| Supplement modules in the source audit | 5,597 | 3,261 |
| Declarations audited in these modules | 111,760 | 69,560 |
| Declarations visited including dependencies | 250,902 | 204,327 |
| Manifest theorem bodies / literal closed types | 847 / 145 | 828 / 126 |
| Including individual types behind the grouped entries | 1,542 / 840 | 926 / 224 |
| Kernel checks | Lean, Lean4Lean, Nanoda | Lean, Lean4Lean |

**Included.** We recompiled the 3,261 modules in import order, assembled an entry from [135 imports](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/docs/period-review-imports.txt) and selected the original manifest entries present in that environment. The selection includes Theorem 1.1 and the [arithmetic](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/PeriodGeometricResults/Arithmetic.lean) and [bundle](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/PeriodGeometricResults/Bundles.lean) groups. Checking their 100 constituent theorems in the export gives 98 additional bodies with literal closed types. Neither the source audit nor the export check found unexpected axioms. Lean and Lean4Lean accepted the same 2,295,650,242 bytes. The SHA-256 before and after was `8cbd65a36c2d12f6f0eee6ab3958fb10db09a3372e21abf32b7d9f6f3d379506`.

**Omitted.** The 19 entries on lines 818–820, 827–831, 833–834, 837, 839–840 and 842–847 all have named closed types. They include four other geometric groups, the Deligne curve and curve pullback results, and the Saito curve and combined results. We examined their statements. We have no fresh kernel verdict for them or for the [complete December 20 export](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/docs/periods-export.sha256).

**Reproduction.** Run `python -m scripts.check_period_subset` to check the import list, manifest selection and source inventory without running Lean. Add `--replay` to build via Lake and check the proof file with both kernels. The [script](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/scripts/check_period_subset.py) fixes the digests and checks the individual types behind both included groups. We compared its inputs with the direct build and tested its Lake command plan separately. The Lake command sequence itself was not rerun end to end.

### Conditions of verification

**Build conditions.** The Windows runs used Lean 4.35.0 at `eb6cafb`. All 13,304 Lean files and 46 configuration files tracked in the 11 dependency checkouts matched the corresponding blobs at the pinned revisions after normalization of Windows line endings. The checks reused compiled dependencies and earlier project builds. New sources were compiled with `autoImplicit=false` and `warningAsError=true`. The large rebuild used direct Lean invocations in import order. Lake also loaded all five review configurations with local package paths and reproduced the correspondence export and an earlier, smaller export for tetration. This was not a clean build of the complete dependency tree.

## Reproduce the checks

Use the [pinned Lean toolchain](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/lean-toolchain), the [root manifest](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/lake-manifest.json) and Python 3.11 or later. From the repository root, run

```sh
lake exe cache get
python -m unittest scripts.test_check_extensions
python scripts/check_extensions.py reviews --replay
```

Use the group name from the table to build an individual example. The period group imports several thousand modules. `--replay` checks the export with Lean’s kernel. For a second check use `lean4lean --import .lake/<group>.ndjson`. The optional `--three-kernels` also requires Nanoda. The [proof checksums](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/docs/review-exports.sha256) use the driver's default output paths. The [file checksums](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/docs/receipts/e59218c/files.sha256) identify this edition of the manuscripts, submission packages, new Lean modules and target lists. To compare bytes on a system with `sha256sum`, run

```sh
# With the reviewed tree checked out at e59218c
sha256sum -c docs/review-files.sha256
sha256sum -c docs/review-exports.sha256
```

The [earlier build guide](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/docs/Extensions.md) explains the original six groups and the separate root checks. The [Kneser](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/kneser/README.md) and [correspondence](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/speissegger/README.md) guides cover the independent statement comparisons. Their archived receipts retain their original dates and scope. The new proofs are in the repository, outside the two historical Lean bundles in the submission ZIPs.
