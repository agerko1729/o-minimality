# Review of the five o-minimality papers

**21 December 2026 · Internal AI review of [revision `222ed5b`](https://github.com/agerko1729/o-minimality/tree/222ed5bd4a13b45f0dd0a6e81e2a80a47bfc39b8).** The reports distinguish objections to the statements as submitted from counterexamples to possible generalizations. They identify revisions, earlier results that limit the novelty claims and steps that still warrant independent scrutiny.

## Conclusions for each paper

The five sets of main claims survived these tests **on the revised readings**. Several stronger readings are false.

| Paper and full review | Objection | Result after revision |
| --- | --- | --- |
| [Dulac maps](../papers/dulac/paper.pdf) · [Review](../papers/dulac/REVIEW.md) | Naming a graph could leave it empty. Two fixed transverse segments can defeat joint definability. | A sector and admissible sections give actual first hits. For a fixed polynomial field and target, marked returns work even with disconnected targets. Proposition 7.4 gives the precise family criterion. A quintic shows why a test of the endpoints alone fails. |
| [Correspondences](../papers/speissegger/speissegger-arxiv.pdf) · [Review](../papers/speissegger/ADVERSARIAL.md) | Full scalar intervals may oscillate at the far end. Uniform asymptotics need not give a definable family. A $C^1$ slope need not admit an analytic graph equation. | Distinguish full geometric graphs from short scalar germs. Section 6 treats leaves that turn inside a given cell. Derive the endpoint equation on a suitable open region **after** proving joint definability. |
| [Kneser's tetration](../papers/kneser/paper.pdf) · [Review](../papers/kneser/REVIEW.md) | Real normalization and the proposed test on the complex chord both fail to single out the solution. The forward linearization depends on the logarithm branch. | Section 6.5 gives a shorter proof with a sharp depth cutoff. Section 8.5 constructs an Abel function passing the chord test with a prescribed repeated interior value. Section 8.6 proves uniqueness from either univalence on the region or a uniform bound on interior preimages and the two endpoint limits. Section 9 derives the uniformizer's positive increment and the real shift. |
| [Log-Noetherian and Pfaffian structures](../papers/sharp-ln/paper.pdf) · [Review](../papers/sharp-ln/REVIEW.md) | Local derivative rules can be cheap while their full graphs are arbitrarily costly. A choice of rule type per chain leaves mixed rows untreated. | Lean now permits the choice in each row. Original degree-one Pfaffian charges need a uniform comparison. The LN-exponential result is unconditional. The filtration with effective cell bounds may have larger levels than the starting filtration. |
| [Algebraic periods](../papers/sharp-periods/paper.pdf) · [Review](../papers/sharp-periods/REVIEW.md) | Closure only in each fiber, equality of ranks and agreement of ambient scalar germs each give the wrong test. | Require a closed marking in the total space, natural stalk comparison and path independence of **values**. Rational stability in all degrees gives the same definable sets after subdivision. Diagram size is an input to the estimates. |

**Common ground in the trajectory papers.** Dulac Appendix A.1 compares the equations in five models. With compatible domain choices, the formal expansion defines all the chosen written endpoints. Correspondences Appendix B.6 adds the tails in Theorem 3.1 in both expansions. The ray test is stronger than definability. Even $e^{-t^2}$ fails its leading-term condition. Neither comparison identifies the full expansions.

**Two quantitative benchmarks.** In the polynomial expression filtration, Sharp LN Proposition 9.1 obtains the optimal unary degree exponent $2^{F-1}$ at format $F$. Its lower bound holds in every sharp filtration. For the particular degree rescaling in the period paper, §4.7 shows that the universal exponent must be at least $2^{F-1}q(F)+1$, where $q(F)=4(F+3)(1000^{F+2}+2)$. Equation (2.2) bypasses this large exponent for a fixed elliptic oval. Its explicit bound is $2d+1+8d(d+1)r(2d+r+5)^3$ for input degree $d\ge1$ and polynomial test degree $r\ge0$. The [calculator](../papers/sharp-periods/checks/period_bounds.py) evaluates it. These new estimates are outside Lean.

**Shared improvement.** In §4 of the LN paper and §7 of the period paper, a second application of coarea and the fact that a compact regular level covers a circle replace the argument using a sample from each boundary loop. The degree exponent in one step of the written zero count drops from $7e$ to $4e$. This estimate and the [independent check of cancellation on singular boundaries](../papers/sharp-ln/REVIEW.md#2-can-all-flags-through-a-collapsed-face-be-discarded) apply to both papers. The formal proofs use different estimates.

**Attribution.** The [source guide](../CREDITS.md) links to earlier public proposals for transition maps. The [updated attribution of the Abel project](https://github.com/archernikov/abel-formalization/blob/8edcec87696bda6a7253221a3007da97d1db4b65/README.md) credits Artem Chernikov, Elliot Kaplan and Adele Padgett. The comparison is with the public code. Their manuscript is private. The Kneser review also identifies Carleman's integral kernel and tests the published boundary criterion of Trappmann and Kouznetsov. The two sharpness reviews explain where they share a proof and where prior definability results stop short of the quantitative claims.

**What still deserves scrutiny.** The endpoint expansion and the formal expansion in the trajectory papers have no proof of equality. The new finite height proof for Kneser uses an explicit change of variables and a perturbation estimate on paper. The chord counterexample uses holomorphic approximation. The repair uses spherical area. Both are outside Lean. The sharpness arguments depend on precise conventions for filtration costs. The period proof gives no cost for producing a diagram from arbitrary singular equations. Kernel replay alone cannot settle the interpretation of historical texts, priority or the validity of a different written derivation. Independent human peer review is pending.

## New Lean checks

Each group has its own target list and export. The audit visits all declarations of the new modules, including private proofs, and the dependencies of both these declarations and the listed theorems. A two-column entry requires the indicated literal closed theorem type. A one-column entry requires a theorem body. It has no independent statement comparison.

| Group and target list | Lean source | Targets | Declarations in new modules | Visited including dependencies |
| --- | --- | ---: | ---: | ---: |
| [`review-dulac`](../papers/dulac/checks/targets.txt) | [DisconnectedReturn](../papers/dulac/checks/DisconnectedReturn.lean) | 21 | 118 | 112,578 |
| [`review-speissegger`](../papers/speissegger/checks/targets.txt) | [AnalyticWindow](../papers/speissegger/checks/AnalyticWindow.lean) | 3 | 10 | 27,175 |
| [`review-kneser`](../papers/kneser/checks/targets.txt) | [Simultaneous](../papers/kneser/checks/Simultaneous.lean) | 7 | 42 | 19,358 |
| [`review-sharp-ln`](../papers/sharp-ln/checks/targets.txt) | [MixedRows](../papers/sharp-ln/checks/MixedRows.lean) | 3 | 76 | 68,711 |
| [`review-sharp-periods`](../papers/sharp-periods/checks/targets.txt) | [ScopeCheck](../papers/sharp-periods/checks/ScopeCheck.lean) | 4 | 19 | 163,730 |

The last group explicitly includes the original theorem `SharpPeriods.theorem11` with closed type `SharpPeriods.Theorem11`. The other three targets check the elliptic example, including positivity for a nonempty example. Counts of visited declarations overlap between groups.

**Results.** All 38 target bodies were present, including 37 additions. Three target types were checked literally. The declaration audit and independent stream check found no axioms beyond `propext`, `Classical.choice` and `Quot.sound`. Lean's kernel and `lean4lean` accepted all five final exports. A third checker, `con-ron --verified`, accepted the correspondence and Kneser exports. Optional attempts on the two LN exports (the older LN-exponential proof and the mixed-row supplement) stopped under memory pressure without a verdict. The [digests](review-exports.sha256) were unchanged across the successful checks.

We also tested the audit on a deliberately incorrect literal type that was definitionally equal to the advertised type, a missing target, a definition in place of a theorem and an unused private axiom. It rejected all four. The tests of the Python driver include altered proof bytes, an unexpected axiom, a theorem with a missing body and an incorrect or open theorem type.

## Earlier proofs checked again

The original target lists give additional protection against mistaking a modified statement for the one previously checked. The fresh exports below reproduced the historical SHA-256 values. Paths and older records are linked. Lean’s kernel and `lean4lean` accepted the corresponding streams.

| Original project or supplement | Targets | Record |
| --- | ---: | --- |
| Dulac and Wilkie | 38 | [Root audit](Verification.md). It visited 118,198 declarations, including 10,519 in 384 project modules. |
| LN with unrestricted exponential | 110 | [Root audit](SharpLN.md#reproduce-the-checks). It visited 75,574 declarations, including 12,068 in 602 project modules. |
| Quantitative Pfaffian theorem | 95 | [Target list](pfaffian-targets.txt) and [export](pfaffian-export.sha256) |
| Preliminary period estimates | 12 | [Target list](period-targets.txt) and [supplement exports](extension-exports.sha256) |
| Kneser identification | 1 | [Target list](../papers/kneser/formal/targets.txt) and [supplement exports](extension-exports.sha256) |
| Scalar Pfaffian charges | 13 | [Target list](../papers/sharp-ln/formal/targets.txt) and [supplement exports](extension-exports.sha256) |
| Joint correspondence results | 19 | [Target list](../papers/speissegger/formal/targets.txt) and [supplement exports](extension-exports.sha256) |

In the last row a shared cache initially gave a different export. Two private object files differed between builds. Recompiling `Speissegger.Scalar.Split` and `Speissegger.Subanalytic.Scales` from the pinned sources reproduced the objects in the clean build. With those objects, the 19-target audit again visited 119,444 declarations and the export matched the release.

**Independent statements.** For [Kneser](../papers/kneser/lean/PROOF.md), both statement and proof exports matched the original digests. The comparison checked 17 closed types and 49 proof targets, including the definitions of the challenge. Altering the shift or the interpretation of analytic symbols failed the comparison. Windows Application Control blocked Nanoda with error 4551, so the original three-kernel script did not issue a fresh receipt. Lean, `lean4lean` and a separate verified `con-ron` run accepted the same proof bytes. The release receipts remain unchanged.

For the [correspondence archive](../papers/speissegger/verification.txt), the isolated statement build excluded the research dependencies. Its 94,704,324-byte export was an identical prefix of the 1,471,131,090-byte proof export. Both digests matched the archive. Lake recursively compared 39 closed types and all primitives and checked the axiom dependencies of 105 theorems. Six alterations to the statements failed the comparison. Lean’s kernel, `lean4lean` and `con-ron --verified` accepted the same proof bytes.

**Large period supplement.** The four-target review group replays [the closed main theorem](../papers/sharp-periods/formal/PeriodTheorem11.lean) and the new elliptic results. The [original full supplement](../papers/sharp-periods/formal/targets.txt) has 847 targets. The historical [supplement receipt](extension-exports.sha256) is separate. We have no fresh receipt for the full 847-target stream.

**Build conditions.** The Windows runs used Lean 4.35.0 at `eb6cafb`. All 13,304 Lean files and 46 configuration files tracked in the 11 dependency checkouts matched the corresponding blobs at the pinned revisions after normalization of Windows line endings. The checks reused compiled dependencies and earlier project builds. New sources were compiled with `autoImplicit=false` and `warningAsError=true`. The large rebuild used direct Lean invocations in import order. Lake also loaded all five review configurations with local package paths and reproduced the correspondence export and an earlier, smaller export for tetration. This was not a clean build of the complete dependency tree.

## Reproduce the checks

Use the [pinned Lean toolchain](../lean-toolchain), the [root manifest](../lake-manifest.json) and Python 3.11 or later. From the repository root, run

```sh
lake exe cache get
python -m unittest scripts.test_check_extensions
python scripts/check_extensions.py reviews --replay
```

Use the group name from the table to build an individual example. The period group imports several thousand modules. `--replay` checks the export with Lean’s kernel. For a second check use `lean4lean --import .lake/<group>.ndjson`. The optional `--three-kernels` also requires Nanoda. The [proof checksums](review-exports.sha256) use the driver's default output paths. The [file checksums](review-files.sha256) identify this edition of the manuscripts, submission packages, new Lean modules and target lists. To compare bytes on a system with `sha256sum`, run

```sh
sha256sum -c docs/review-files.sha256
sha256sum -c docs/review-exports.sha256
```

The [earlier build guide](Extensions.md) explains the original six groups and the separate root checks. The [Kneser](../papers/kneser/README.md) and [correspondence](../papers/speissegger/README.md) guides cover the independent statement comparisons. Their archived receipts retain their original dates and scope. The new proofs are in the repository, outside the two historical Lean bundles in the submission ZIPs.

## Manuscript and example checks

The five PDFs were rebuilt from the revised TeX and inspected page by page. All citation keys and cross-references resolved. The review checked bibliographic links and compared the main priority and scope claims with the cited works. The ZIP tests compare every entry and the correspondence abstract with the submission metadata. To repeat the finite checks, run

```sh
python papers/kneser/check_sources.py
python papers/sharp-ln/checks/run_checks.py
python papers/sharp-periods/checks/check_index.py --all --test-mutations
python papers/sharp-periods/checks/check_constants.py
python papers/sharp-periods/checks/check_new.py
node papers/sharp-periods/checks/check_surface.js
```

The surface and sign calculations test particular instances. They cannot prove the stated uniform bounds or independently verify all the constants in the written arguments.
