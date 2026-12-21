# Review of the five o-minimality papers

Internal historical review · [Recorded text at e59218c](https://github.com/agerko1729/o-minimality/blob/e59218c1977310c9bdafeb4676821e824a471b3b/docs/AdversarialReview.md) · [Review edition 1 and response](ReviewResponse.md)

For Kneser, references below to §6.5 and §§6.1–6.4 refer to the [reviewed PDF](https://github.com/agerko1729/o-minimality/blob/e59218c1977310c9bdafeb4676821e824a471b3b/papers/kneser/paper.pdf). The finite proof is in §6.2 of review edition 1 and the longer descent is in Appendix A.

**21 December 2026 · Internal AI review of [revision `222ed5b`](https://github.com/agerko1729/o-minimality/tree/222ed5bd4a13b45f0dd0a6e81e2a80a47bfc39b8).** The reports distinguish objections to the statements as submitted from counterexamples to possible generalizations. They identify revisions, earlier results that limit the novelty claims and steps that still warrant independent scrutiny.

## Second reading of the five manuscripts

The [first revision, `fb3934c`](https://github.com/agerko1729/o-minimality/tree/fb3934c4b43d27b8d650f6bd800fc442e1f91a5b), still obscured several hypotheses and made some contributions look more independent of earlier work than they are. The links lead to the objections and sources. The changes are in the manuscripts.

- [Dulac maps](../papers/dulac/REVIEW.md#second-reading-of-the-manuscript). Kaiser, Rolin and Speissegger already treated joint passages with fixed nonresonant linear parts and common section domains. Section 1.2 explains why varying the ratio of a linear saddle over an open interval forces the expansion to define the unrestricted exponential.
- [Correspondences](../papers/speissegger/ADVERSARIAL.md#second-reading-of-the-manuscript). Section 9 shows why a fixed linear part cannot guarantee a common passage domain. **Proposition 10.2 now requires one globally subanalytic family of fields.** Cycles of polynomial fields of growing degree can tend to a circle while their lengths diverge. The review even puts these examples in [one jointly smooth family](../papers/speissegger/ADVERSARIAL.md#would-one-jointly-smooth-family-suffice-in-proposition-102). The earlier Hausdorff limit theorem gives a definable path after constructing a definable family of parametrizations.
- [Kneser’s tetration](../papers/kneser/REVIEW.md#follow-up-on-readability-and-attribution). Padgett proposed the precise expansion. Section 1 explains the equivalence of the domain conventions. The paper traces seven adaptations of the shifted-exponential proof and lets a reader finish the shorter route entirely in §6.5.
- [Log-Noetherian functions](../papers/sharp-ln/REVIEW.md#second-review-of-exposition-and-attribution). Once the base has sharp cell decomposition, earlier results of Carmon and of Binyamini, Carmon and Novikov give sharpness after adjoining exponential. Section 11.1 explains why this argument leaves the original bounds on graph costs to be proved.
- [Algebraic periods](../papers/sharp-periods/REVIEW.md#readability-and-attribution-at-fb3934c). The analytic Proposition 2.1 follows from the log-Noetherian companion with a primitive recursive increase in format and at most triple the degree. Section 4 derives costs from the geometric input. Appendix D distinguishes choosing one cycle multiple on each whole component from allowing arbitrarily many cuts.

The second reading changed no Lean source. The new examples and alternative deductions are written arguments. The **kernel checks** below concern the first revision. The [manuscript checksums](receipts/e59218c/files.sha256) cover the manuscripts at `e59218c`.

**Limits of the source comparisons.** A talk can document the question someone asked or the result they announced. It cannot settle a dispute about the proof. The comparison for the shifted exponential uses the public code. The discussion of Seo uses a [seminar abstract](https://math.mcmaster.ca/events/model-theory-seminar-ilgwon-seo/). The claim about projections in [Long’s preprint](https://hexagonmath.org/pdf/2612.03174v1) is unverified here. The periods paper makes the consequence for simultaneous definability of two complex Legendre periods conditional on it. None of the bounds uses that claim.

## Conclusions for each paper

I found no counterexample to the five sets of main claims **with the hypotheses and quantifier order specified in the revisions**. I would require those qualifications before circulating the results. Some objections below concern the original writing or the scope of an archived Lean statement. Others are counterexamples to stronger statements. The individual reports say which is which.

| Paper and full review | Objection | Result after revision |
| --- | --- | --- |
| [Dulac maps](https://github.com/agerko1729/o-minimality/blob/e59218c1977310c9bdafeb4676821e824a471b3b/papers/dulac/paper.pdf) · [Review](../papers/dulac/REVIEW.md) | Naming a graph could leave it empty. Two fixed transverse segments can defeat joint definability. | A sector and admissible sections give actual first hits. For a fixed polynomial field and target, marked returns work even with disconnected targets. Proposition 7.4 gives the precise family criterion. One family keeps the two target points fixed. Each separate puncture test is semialgebraic. The joint test fails. |
| [Correspondences](https://github.com/agerko1729/o-minimality/blob/e59218c1977310c9bdafeb4676821e824a471b3b/papers/speissegger/speissegger-arxiv.pdf) · [Review](../papers/speissegger/ADVERSARIAL.md) | Full scalar intervals may oscillate at the far end. Uniform asymptotics need not give a definable family. A $C^1$ slope need not admit an analytic graph equation. | Distinguish full geometric graphs from short scalar germs. Section 6 treats leaves that turn inside a given cell. Derive the endpoint equation on a suitable open region **after** proving joint definability. |
| [Kneser's tetration](https://github.com/agerko1729/o-minimality/blob/e59218c1977310c9bdafeb4676821e824a471b3b/papers/kneser/paper.pdf) · [Review](../papers/kneser/REVIEW.md) | Real normalization and the proposed test on the complex chord both fail to single out the solution. The forward linearization depends on the logarithm branch. | Section 6.5 gives a shorter proof with a sharp depth cutoff. Section 8.5 constructs an Abel function passing the chord test with infinitely many interior preimages of a chosen value. Section 8.6 proves uniqueness from either univalence on the region or a uniform bound on interior preimages and the two endpoint limits. Section 9 derives the real shift, corrects the vertex series and proves that interior injectivity suffices. |
| [Log-Noetherian and Pfaffian structures](https://github.com/agerko1729/o-minimality/blob/e59218c1977310c9bdafeb4676821e824a471b3b/papers/sharp-ln/paper.pdf) · [Review](../papers/sharp-ln/REVIEW.md) | Local derivative rules can be cheap while their full graphs are arbitrarily costly. A choice of rule type per chain leaves mixed rows untreated. | Lean now permits the choice in each row. Original degree-one Pfaffian charges need a uniform comparison. The LN-exponential result is unconditional. The filtration with effective cell bounds may have larger levels than the starting filtration. |
| [Algebraic periods](https://github.com/agerko1729/o-minimality/blob/e59218c1977310c9bdafeb4676821e824a471b3b/papers/sharp-periods/paper.pdf) · [Review](../papers/sharp-periods/REVIEW.md) | Closure only in each fiber, equality of ranks and agreement of ambient scalar germs each give the wrong test. | Require a closed marking in the total space, natural stalk comparison and path independence of **values**. Rational stability in all degrees gives the same definable sets after subdivision. Diagram size is an input to the estimates. |

### Where to start and where a shortcut would fail

- **Dulac.** Read §4.4 for actual passage in one sector. Start at §5 for the joint polynomial theorem. Its local-to-global step needs one bound on the number of pieces. The two plots in §7 show how an endpoint can conceal a full turn.
- **Correspondences.** Use the proof guide in §1.3. For almost regular germs follow §§2–4. For the family theorem, the short classical proof in §7.5 handles transfer. The calculations in §8 are still needed to recover trajectories.
- **Kneser.** For o-minimality alone use the real theorem of §§2–6 with Kneser’s Satz 9 and its normalization. For the shorter height argument go from (6.1) to §6.5. Read §§7–9 if the existence, normalization or uniqueness of the complex coordinate is at issue.
- **Log-Noetherian.** Follow §§2–9 and §11.1 for the LN base. The exponential step in §1.2 uses a single equation. The iteration in §10 and the tests of the presentation costs in §11 concern the more general extension. Section 12 states the extra hypotheses of the arbitrary-base Lean theorem.
- **Periods.** Start with §2.3 and Appendix D for a bound one can evaluate. For a new family read §3.4 before using the counts in §4. The diagrams and size estimates in Appendices A–C are essential if the question is what the family costs.

### Comparisons and further results

**Common ground in the trajectory papers.** Dulac Appendix A.1 compares the equations in five models. With compatible domain choices, the formal expansion defines all the chosen written endpoints. Correspondences Appendix B.6 adds the tails in Theorem 3.1 in both expansions. The ray test is stronger than definability. Even $e^{-t^2}$ fails its leading-term condition. Neither comparison identifies the full expansions.

**Changes of scale.** In Correspondences Appendix B.2, the fixed Puiseux step chooses a new variable with a nonzero limit. Persistent order then forces order two. With the coefficient scale in the family proof the limit can be zero and **any** order $k\ge3$ can persist.

**Logarithmic depth.** The [review](../papers/kneser/REVIEW.md#how-far-must-the-logarithmic-comparisons-go) reduces the test in §6.5 to $2d+1$ comparisons for two initial jets of order $d$. The [exact height for shifted towers can change under Hermite interpolation](../papers/kneser/REVIEW.md#what-changes-under-hermite-interpolation). The Lean height theorem proves the algebraic count under supplied growth hypotheses.

**Pfaffian closure.** Sharp LN Corollary 10.3 gives effective sharpness of the full closure of an effectively sharp base. In one filtration an open domain and a $C^1$ hyperplane incidence at $(F,D)$, $D\ge1$, give each individual Rolle leaf cost $(F+1,D)$. This does not make an arbitrary choice of leaves jointly definable. The [review](../papers/sharp-ln/REVIEW.md#does-the-full-pfaffian-closure-have-sharp-costs) separates the use of Jones and Speissegger for the closure from the geometric proof of the leaf cost. It compares the result with the bounds of Fratarcangeli and of Fornasiero and Servi. The corollary is outside Lean.

**Two quantitative benchmarks.** In the polynomial expression filtration, Sharp LN Proposition 9.1 obtains the optimal unary degree exponent $2^{F-1}$ at format $F$. Its lower bound holds in every sharp filtration. For the particular degree rescaling in the period paper, §4.7 shows that the universal exponent must be at least $2^{F-1}q(F)+1$, where $q(F)=4(F+3)(1000^{F+2}+2)$.

**Fixed elliptic oval.** Equation (2.2) of the period paper bypasses this large exponent. Appendix D proves the explicit bound $6r^2+(9d-8)r+2d-1$ for input degree $d\ge1$ and polynomial test degree $r\ge0$. For $r\ge1$ the worst-case order $dr+r^2$ is optimal. The [calculator](../papers/sharp-periods/checks/period_bounds.py) compares this bound to the classical Pfaffian estimate. At $d=5$, $r=2$ they give 107 and 2,358,251 components, respectively. These new estimates are outside Lean.

**Shared improvement.** In §4 of the LN paper and §7 of the period paper, a second application of coarea and the fact that a compact regular level covers a circle replace the argument using a sample from each boundary loop. The degree exponent in one step of the written zero count drops from $7e$ to $4e$. This estimate and the [independent check of cancellation on singular boundaries](../papers/sharp-ln/REVIEW.md#2-can-all-flags-through-a-collapsed-face-be-discarded) apply to both papers. The formal proofs use different estimates.

**Two period comparisons that fail.** [Two Kummer examples](../papers/sharp-periods/REVIEW.md#prescribed-flags-and-geometric-flags) distinguish the boundary conditions C1 and C2 for supplied flags on geometric local systems. Even satisfying both need not recover the geometric flags. A [pair of crossing lines](../papers/sharp-periods/REVIEW.md#why-separate-bounds-on-crossing-poles-can-give-the-wrong-cohomology) contradicts the pole cutoff in [Scheiblechner’s preprint, version 4, Lemma 4.1](https://arxiv.org/pdf/0905.2212#page=14). At every cutoff a spurious class survives. Taking the image of the map to the next cutoff recovers the right cohomology under the stated hypotheses. The review credits the earlier results on pole order and explains why the paper’s smooth logarithmic argument survives. These are written arguments. The journal version of the cited lemma was unavailable.

### Earlier work and remaining risks

**Attribution.** The [source guide](../CREDITS.md) links to earlier public proposals for transition maps. The [updated attribution of the Abel project](https://github.com/archernikov/abel-formalization/blob/8edcec87696bda6a7253221a3007da97d1db4b65/README.md) credits Artem Chernikov, Elliot Kaplan and Adele Padgett. The comparison is with the public code. Their manuscript is private. The Kneser review also identifies Carleman's integral kernel and tests the published boundary criterion of Trappmann and Kouznetsov. [The printed summation range on Kneser’s final page](../papers/kneser/REVIEW.md#is-the-index-range-on-knesers-last-page-possible) excludes a nonzero linear term. The corrected expansion uses a periodic correction with precedents in Levenstein and Paulsen. The two sharpness reviews explain where they share a proof and where prior definability results stop short of the quantitative claims.

**What still deserves scrutiny.** The endpoint expansion and the formal expansion in the trajectory papers have no proof of equality. The second Dulac quintic and the comparison of scales are written examples. The new finite height proof for Kneser uses an explicit change of variables and a perturbation estimate on paper. The chord counterexample uses holomorphic approximation. The repair uses spherical area and the vertex series. These proofs and the correction to the index range are outside Lean. The sharpness arguments depend on precise conventions for filtration costs. The period proof gives no cost for producing a diagram from arbitrary singular equations. Kernel replay alone cannot settle the interpretation of historical texts, priority or the validity of a different written derivation. Independent human peer review is pending.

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

We also tested the audit on a deliberately incorrect literal type that was definitionally equal to the advertised type, a missing target, a definition in place of a theorem and an unused private axiom. It rejected all four. All 18 regression tests passed. They include altered proof bytes, an unexpected axiom, a theorem with a missing body and an incorrect or open theorem type.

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

### Large period supplement

The four-target review group above replays [the closed main theorem](../papers/sharp-periods/formal/PeriodTheorem11.lean) and three elliptic results. The table below concerns the earlier [847-target manifest](../papers/sharp-periods/formal/targets.txt). Its later entries include groups of many theorems. Counting each group as a single theorem exaggerates the fraction of the mathematics revisited.

| Scope | December 20 [full record](SharpPeriods.md#results-on-20-december-2026) | December 21 selection |
| --- | ---: | ---: |
| Supplement modules in the source audit | 5,597 | 3,261 |
| Declarations audited in these modules | 111,760 | 69,560 |
| Declarations visited including dependencies | 250,902 | 204,327 |
| Manifest theorem bodies / literal closed types | 847 / 145 | 828 / 126 |
| Including individual types behind the grouped entries | 1,542 / 840 | 926 / 224 |
| Kernel checks | Lean, Lean4Lean, Nanoda | Lean, Lean4Lean |

**Included.** We recompiled the 3,261 modules in import order, assembled an entry from [135 imports](period-review-imports.txt) and selected the original manifest entries present in that environment. The selection includes Theorem 1.1 and the [arithmetic](../papers/sharp-periods/formal/PeriodGeometricResults/Arithmetic.lean) and [bundle](../papers/sharp-periods/formal/PeriodGeometricResults/Bundles.lean) groups. Checking their 100 constituent theorems in the export gives 98 additional bodies with literal closed types. Neither the source audit nor the export check found unexpected axioms. Lean and Lean4Lean accepted the same 2,295,650,242 bytes. The SHA-256 before and after was `8cbd65a36c2d12f6f0eee6ab3958fb10db09a3372e21abf32b7d9f6f3d379506`.

**Omitted.** The 19 entries on lines 818–820, 827–831, 833–834, 837, 839–840 and 842–847 all have named closed types. They include four other geometric groups, the Deligne curve and curve pullback results, and the Saito curve and combined results. We examined their statements. We have no fresh kernel verdict for them or for the [complete December 20 export](periods-export.sha256).

**Reproduction.** Run `python -m scripts.check_period_subset` to check the import list, manifest selection and source inventory without running Lean. Add `--replay` to build via Lake and check the proof file with both kernels. The [script](../scripts/check_period_subset.py) fixes the digests and checks the individual types behind both included groups. We compared its inputs with the direct build and tested its Lake command plan separately. The Lake command sequence itself was not rerun end to end.

### Conditions of verification

**Build conditions.** The Windows runs used Lean 4.35.0 at `eb6cafb`. All 13,304 Lean files and 46 configuration files tracked in the 11 dependency checkouts matched the corresponding blobs at the pinned revisions after normalization of Windows line endings. The checks reused compiled dependencies and earlier project builds. New sources were compiled with `autoImplicit=false` and `warningAsError=true`. The large rebuild used direct Lean invocations in import order. Lake also loaded all five review configurations with local package paths and reproduced the correspondence export and an earlier, smaller export for tetration. This was not a clean build of the complete dependency tree.

## Reproduce the checks

Use the [pinned Lean toolchain](../lean-toolchain), the [root manifest](../lake-manifest.json) and Python 3.11 or later. From the repository root, run

```sh
lake exe cache get
python -m unittest scripts.test_check_extensions
python scripts/check_extensions.py reviews --replay
```

Use the group name from the table to build an individual example. The period group imports several thousand modules. `--replay` checks the export with Lean’s kernel. For a second check use `lean4lean --import .lake/<group>.ndjson`. The optional `--three-kernels` also requires Nanoda. The [proof checksums](review-exports.sha256) use the driver's default output paths. The [file checksums](receipts/e59218c/files.sha256) identify this edition of the manuscripts, submission packages, new Lean modules and target lists. To compare bytes on a system with `sha256sum`, run

```sh
# With the reviewed tree checked out at e59218c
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
