# Which proof should I check?

To build and replay all five, run `python scripts/check_headlines.py` at the root. See [requirements, paper selection and fresh builds](HeadlineBuild.md).

For the endpoint equations, two tetration supplements, generated exponential filtration and oval geometry, see [module-only rechecks](HeadlineBuild.md#rechecking-individual-supplements).

Choose a claim below. Its link opens the formal statement or the guide to the exact archive entry. This page gives the [supplement commands](#supplement-commands) and the [root and standalone commands](#root-and-standalone-commands). The [review response](ReviewResponse.md) distinguishes written deductions from formal results.

- A build compiles the selected imports. An audit checks declarations and axioms. A replay submits proof terms to a kernel.
- A **name** selects a theorem. A **named type** also requires the exact constant shown, with no arguments or universe parameters. Its definition can still change. A matching export digest protects the bytes of the reachable proof and statement dependencies against such drift relative to the selected receipt.
- The two **standalone** comparisons additionally compile specifications in isolation and compare definitions. None of these tests establishes that a specification translates a paper or a historical question correctly.

`lake build` selects four root libraries. It omits both standalone comparisons and the main period theorem. The supplement driver also omits the standalone comparisons and the two root audits.

## Dulac maps and first returns

**Theorems 1.1, 1.2 and 7.1. Sector first hits, polynomial families and connected returns**

[`DulacOmin.physical_maps`](../DulacOmin/Theorems.lean) · [`root-dulac`](#root-dulac) · name

Read `dulac_transition` for existence and `Common.firstReturns` for the trace. A separate [check of the five equations](../papers/dulac/README.md#five-endpoint-equations) compares the pointwise fields and proves endpoint agreement on valid inputs. The [interpretation on common domains](Proofs.md#which-endpoint-language) remains written. Lean bounds [cut times](../DulacOmin/Cuts.lean) by twice the number of edges.

**Proposition 7.4. Disconnected targets**

[`DulacOmin.Returns.disconnected_criterion`](../papers/dulac/checks/DisconnectedReturn/References.lean) · [`review-dulac`](#supplement-commands) · named type `DulacOmin.Returns.DisconnectedCriterion`

The field and target are jointly definable. Lean bounds binary depth and proves the [moving-puncture test](../papers/dulac/checks/DisconnectedReturn/Interiors.lean). The explicit leg count and the rotation example are written.

**Theorem 8.2. Analytic topological saddles**

[`DulacOmin.analytic_charts`](../papers/dulac/formal/SaddleCheck.lean) · [`speissegger`](#supplement-commands) · named type `DulacOmin.AnalyticChartClaims`

This route requires an orbital chart and, for actual sector hits, admissible gates. It bypasses the resolution hypothesis in the root proof.

## Correspondence maps and almost regular germs

**Corollary 1.1. Global finiteness on the sphere**

[`Speissegger.CompactFamily.global_finiteness`](../papers/speissegger/compact/CompactQuestion.lean) · [`compact-speissegger`](#supplement-commands) · named type `Speissegger.CompactFamily.GlobalFiniteness`

Joint analyticity in local chart coordinates. The parameter set need only be compact. The [proof](../papers/speissegger/compact/CompactProof.lean) also treats an ambient analytic extension and planar cycles contained in a compact set. The [extension to parameter manifolds](../papers/speissegger/speissegger-arxiv.pdf#page=38) is written.

**Global Finiteness Conjecture for analytic singular line fields (§10.1)**

[`Speissegger.AnalyticLines.global_finiteness`](../papers/speissegger/analytic-lines/LineQuestion.lean) · [`lines-speissegger`](#supplement-commands) · named type `Speissegger.AnalyticLines.GlobalFiniteness`

Any compact parameter set in real coordinate space and any open cover of its product with the sphere. Each local generator is tangent and jointly analytic in charts. On each sphere, transition factors are continuous and nonzero on entire overlaps, even at common zeros. The [proof](../papers/speissegger/analytic-lines/LineProof.lean) constructs all the inputs to the two reductions below. It counts isolated regular periodic images without multiplicity. No bound stable under perturbation of the family is asserted.

**Local finite cyclicity for vector fields (§10.1)**

[`Speissegger.Cyclicity.sphere_cyclicity`](../papers/speissegger/cyclicity/CyclicityQuestion.lean) · [`cyclicity-speissegger`](#supplement-commands) · named type `Speissegger.Cyclicity.SphereCyclicity`

The sphere and plane results give open neighbourhoods of compact parameter and phase sets and bound the number of whole cycles there, with isolation tested in the original domain. The plane target is `plane_cyclicity`. Take a singleton parameter and a compact limit periodic set. This supplies a local count. The results about convergence of oriented circuits have separate hypotheses.

**Uniform bound for coherently oriented singular line fields (§10.1)**

[`Speissegger.Cyclicity.signed_finiteness`](../papers/speissegger/cyclicity/SignedQuestion.lean) · [`cyclicity-speissegger`](#supplement-commands) · named type `Speissegger.Cyclicity.SignedFiniteness`

Requires finitely many weighted generators with globally subanalytic, continuously differentiable tangent sums for all sign choices and one coherent choice per parameter. The [proof](../papers/speissegger/cyclicity/CyclicityProof.lean) identifies the unoriented periodic images and their isolation.

**Orienting compatible generators on each sphere (§10.1)**

[`Speissegger.Cyclicity.sign_choice`](../papers/speissegger/orientation/OrientationQuestion.lean) · [`orientation-speissegger`](#supplement-commands) · named type `Speissegger.Cyclicity.SignChoice`

Assumes connected open patches covering the sphere, generators vanishing off their patches, continuous nonzero multipliers on entire overlaps, and either density of regular points or the zero field. The [proof](../papers/speissegger/orientation/OrientationProof.lean) produces the coherent signs needed above. The second target, `analytic_sign_choice`, deduces the density alternative from local analyticity inside each patch.

**Theorem A. Geometric correspondences and almost regular germs**

[`Speissegger.two_conjectures`](../papers/speissegger/anc/TwoConjectures.lean) · [`standalone-sphere`](#standalone-sphere) · isolated type `Speissegger.Plain.TwoConjectures`

Read the distinct-end and cell conditions. For scalar coordinates one needs control up to the ends or a sufficiently short germ. No converse identification of the two languages is claimed.

**Theorem B. Maximal solutions with parameters**

[`Speissegger.initial_value_answer`](../papers/speissegger/lean/Speissegger/InitialValue/Question.lean) · [`standalone-sphere`](#standalone-sphere) · isolated type `Speissegger.InitialValue.Conjecture`

The domain has open phase fibers. Joint definability is over a given globally subanalytic family, with continuous differentiability in the two phase variables only.

**Theorems A–C together. Ordered returns, local passages and sections**

[`Speissegger.Methods.verified`](../papers/speissegger/anc/MethodsClaims.lean) · [`standalone-sphere`](#standalone-sphere) · isolated type `Speissegger.Methods.Claims`

Methods.to_paper and Methods.to_appendix connect the statements. For Theorem C read the [section condition](../papers/speissegger/anc/AlgebraicQuestion.lean) and the [obstruction to extra circuits](../papers/speissegger/anc/CubicQuestion.lean).

**Uniform orbit count for one globally subanalytic family**

[`Speissegger.Appendix.bounded`](../papers/speissegger/anc/BoundQuestion.lean) · [`standalone-sphere`](#standalone-sphere) · isolated type `Speissegger.Bounds.Claim`

Each field must be continuously differentiable on its open phase domain. This input to Corollary 1.1 also applies to the oriented sum of local generators in the written line-field argument.

**Joint progression and local equations**

[`Speissegger.Extensions.verified`](../papers/speissegger/formal/ExtensionsQuestion.lean) · [`speissegger`](#supplement-commands) · named type `Speissegger.Extensions.Claims`

See the [analytic window counterexample](../papers/speissegger/checks/AnalyticWindow.lean) in `review-speissegger` before extending an endpoint equation across a singularity.

**Proposition 10.2. Uniformly parametrized limiting curves**

[`Speissegger.limit_answer`](../papers/speissegger/lean/Speissegger/LimitQuestion.lean) · [`standalone-sphere`](#standalone-sphere) · isolated type `Speissegger.LimitQuestion.Conjecture`

For general families the passage from orbit images to parametrized circuits is written.

## Kneser’s tetration

**Theorem 1.1. The specific inverse**

[`KneserChallenge.verified`](../papers/kneser/lean/CrossCheck/Challenge.lean) · [`standalone-kneser`](#standalone-kneser) · isolated type `KneserChallenge.Statement`

The [proof](../papers/kneser/lean/CrossCheck/ChallengeProof.lean) uses the longer descent. The chord, finite-valence and vertex-series results are separate written claims. Proposition 8.1’s exact logarithmic limit at the vertex has a separate [proof](../papers/kneser/supplement/KneserVertex.lean) and [audit](../papers/kneser/README.md#exact-vertex-limit).

**Theorem 1.2. Preservation for one normalized solution**

[`Short.Full.real_tetration_oMinimal`](../papers/kneser/lean/Short/FullStatement.lean) · [`standalone-kneser`](#standalone-kneser) · isolated type `Short.Full.RealTheorem`

Check analyticity and positive derivative on both sides of the endpoints. Remark 2.3 constructs a continuum of incomparable expansions on paper.

**Identification with the normalized logarithmic cells**

[`Short.Kneser.History.identification`](../papers/kneser/formal/KneserHistoryQuestion.lean) · [`kneser`](#supplement-commands) · named type `Short.Kneser.History.Identification`

Comparison of this specification with Kneser’s German text is a reading obligation.

**Finite height argument and incompatibility of distinct solutions**

[`KneserScope.BoundedEval.localized_scales_height`](../papers/kneser/checks/Simultaneous/Height.lean) · [`review-kneser`](#supplement-commands) · name

This target takes localization and growth data. [Two steps of the shorter proof](../papers/kneser/README.md#finite-depths-and-perturbed-jets) use growth estimates on exact jets to control perturbations and reduce the power-gap tests to pairs with a maximal depth. Obtaining the estimates and the common localization remains on paper. The optimality example is written. See [Simultaneous](../papers/kneser/checks/Simultaneous.lean) for the incompatibility theorem.

## Log-Noetherian and Pfaffian structures

**Theorem 1.2 and Corollary 1.3. LN and exponentiation**

[`SharpLN.sharp_ln_exp_original`](../SharpLN/MainTheorem.lean) · [`root-ln`](#root-ln) · name

Lean counts nearby fibers. The identification with local analytic length remains written. For Conjecture 25 a [supplement](../papers/sharp-ln/exponential/GeneratedExp.lean) treats the generated exponential filtration with graph cost (2,1), assuming a sharp base with cell estimates and only trivial degree-zero sets. The reduction from weaker conventions and the analytic inclusions for Conjectures 29 and 33 are on paper.

**Theorem 1.1. Pfaffian chains over LN**

[`SharpLN.Pfaffian.sharp_ln_pfaffian_original`](../SharpPfaffian/Pfaffian/Original.lean) · [`pfaffian`](#supplement-commands) · named type `SharpLN.Pfaffian.OriginalClaims`

See [the cost conditions](SharpPfaffian.md). The theorem on all stages of the Pfaffian closure by Rolle leaves has a written proof only.

**Mixed row conventions**

[`SharpLN.Triangular.Mixed.ln_mixed_extension`](../papers/sharp-ln/checks/MixedRows.lean) · [`review-sharp-ln`](#supplement-commands) · name

Check the partial graphs and domains supplied in each row. The [charge obstruction](../papers/sharp-ln/formal/PfaffianCharge.lean) in `sharp-ln` tests a different local-cost claim.

**Relative sharpness and the boundary of Corollary 10.3**

[`SharpLN.Pfaffian.relative_extension`](../SharpPfaffian/Pfaffian/Main.lean) · [`pfaffian`](#supplement-commands) · named type `SharpLN.Pfaffian.Relative`

Lean starts from a sharp base with cells, and treats chains. [Corollary 10.3](../papers/sharp-ln/paper.pdf#page=54) gives a different written argument for individual Rolle leaves. The optimal exponent in Proposition 9.1 is also written.

## Algebraic periods

**Theorem 1.1. Scalar language, one filtration and explicit presentations**

[`SharpPeriods.theorem11`](../papers/sharp-periods/formal/PeriodTheorem11.lean) · [`review-sharp-periods`](#supplement-commands) · named type `SharpPeriods.Theorem11`

The effective cost applies to the supplied charted pair, diagram or integral presentation. Finding a diagram and the full comparison with Saito’s theory are outside this result. The group `periods` checks preliminaries only.

**Geometric and mixed comparisons**

[`SharpPeriods.SaitoResults.verified`](../papers/sharp-periods/formal/PeriodSaitoResults.lean) · [`sharp-periods`](#supplement-commands) · named type `SharpPeriods.SaitoResults.Claims`

Check the hypotheses of each [grouped assertion](../papers/sharp-periods/formal/README.md#mixed-hodge-structures). The [dated subset](receipts/e59218c/checks.md#large-period-supplement) omits 19 entries including this one. Theorem 1.1 is included in both selections.

**Marked relative integral and polynomial zeros**

[`SharpPeriods.Example.marked_log_zeros`](../papers/sharp-periods/examples/MarkedLogExample.lean) · [`example-periods`](#supplement-commands) · named type `SharpPeriods.Example.MarkedLogZeros`

The example checks the real-integral route in the geometric filtration. Identification with the particular relative class and the alternate cover computation are written.

**Legendre example. General exponent and explicit quadratic estimate**

[`SharpPeriods.Review.legendre_zero_bound`](../papers/sharp-periods/checks/ScopeCheck.lean) · [`review-sharp-periods`](#supplement-commands) · name

Lean gives one exponent for all substitutions, weights and tests on the full domain. [Theorem 2.4](../papers/sharp-periods/paper.pdf#page=9) proves the explicit bound of 107 for degrees 5 and 2. The [arithmetic](../papers/sharp-periods/oval/Oval.lean) replays with `python scripts/check_oval.py`. It assumes the geometric and analytic inequalities. For disjoint regular graph pieces of one irreducible factor, [the comparison theorem](../papers/sharp-periods/oval-rolle/RolleComparison.lean) uses the actual elliptic integral, a polynomial residual, two applications of Rolle and [affine Bézout](../papers/sharp-periods/oval-rolle/PlaneBezout.lean). The number and existence of those pieces, the global assembly and optimality still require the text.

## Supplement commands

Run at the repository root with Python 3.11+, the [pinned Lean compiler](../lean-toolchain) and [Lake packages](../lake-manifest.json). Use a group from the table for `GROUP`.

```sh
python scripts/check_extensions.py GROUP --dry-run --expect-release
python scripts/check_extensions.py GROUP --replay --expect-release
```

The dry run lists omissions and the expected digest without fetching packages. Replay uses `leanexport` and `leanchecker`. Instead of `--replay`, `--three-kernels` also requires compatible `lean4lean` and `nanoda_bin`. Without either replay flag the driver builds and audits only.

The [default baseline](receipts/2026-12-22-r3/exports.sha256) identifies each expected `.lake/GROUP.ndjson`. The [edition record](receipts/2026-12-22-r3/checks.md) distinguishes fresh replays from inherited results. Omit `--expect-release` to test kernel acceptance without requiring byte identity. See [how to use the two historical period receipts](Extensions.md#choosing-a-baseline).

| Group | Import | Named types / targets | Digest prefix |
| --- | --- | ---: | --- |
| `compact-speissegger` | `CompactProof` | [3 / 3](../papers/speissegger/compact/targets.txt) | `e1a8c7fa011f` |
| `cyclicity-speissegger` | `CyclicityProof` | [3 / 3](../papers/speissegger/cyclicity/targets.txt) | `30c4e313eb2a` |
| `example-periods` | `MarkedLogExample` | [2 / 2](../papers/sharp-periods/examples/targets.txt) | `4c7766bee14e` |
| `kneser` | `KneserComparison` | [1 / 1](../papers/kneser/formal/targets.txt) | `d420c6f00337` |
| `lines-speissegger` | `LineProof` | [1 / 1](../papers/speissegger/analytic-lines/targets.txt) | `547b964e4f2f` |
| `orientation-speissegger` | `OrientationProof` | [2 / 2](../papers/speissegger/orientation/targets.txt) | `57fb7bb58a65` |
| `periods` | `SharpPeriods` | [0 / 12](../docs/period-targets.txt) | `eae4ca290ba7` |
| `pfaffian` | `SharpPfaffian` | [13 / 95](../docs/pfaffian-targets.txt) | `156c007741df` |
| `review-dulac` | `DisconnectedReturn` | [2 / 21](../papers/dulac/checks/targets.txt) | `283dc5218483` |
| `review-kneser` | `Simultaneous` | [0 / 7](../papers/kneser/checks/targets.txt) | `0b8929efe041` |
| `review-sharp-ln` | `MixedRows` | [0 / 3](../papers/sharp-ln/checks/targets.txt) | `7fb61b918290` |
| `review-sharp-periods` | `ScopeCheck` | [1 / 4](../papers/sharp-periods/checks/targets.txt) | `8e4bb26b387a` |
| `review-speissegger` | `AnalyticWindow` | [0 / 3](../papers/speissegger/checks/targets.txt) | `357cd741c965` |
| `sharp-ln` | `PfaffianCharge` | [2 / 13](../papers/sharp-ln/formal/targets.txt) | `b6a4f6fa14fc` |
| `sharp-periods` | `PeriodResults` | [145 / 847](../papers/sharp-periods/formal/targets.txt) | `b2da7860bf73` |
| `speissegger` | `Extensions` | [6 / 19](../papers/speissegger/formal/targets.txt) | `b25802d58db4` |

Numbers count manifest entries. A single entry can bundle many theorems. `original-supplements` (alias `all`) selects six groups. `reviews` selects five. Run `example-periods`, `compact-speissegger`, `lines-speissegger`, `cyclicity-speissegger` and `orientation-speissegger` separately. See the [compact export diagnosis](CompactExport.md) if a cached build fails. The [period subset](../scripts/check_period_subset.py) checks its selection and import inventory by default. Use `python -m scripts.check_period_subset --replay` to submit its separate export to Lean and Lean4Lean.

## Root and standalone commands

### root-dulac

The [Dulac audit](../Audit.lean) restates four properties and tests the project declarations. The [export manifest](targets.txt) selects by theorem name.

To replay, follow the export commands for `solution.ndjson` in the guide. The two commands below build and audit only.

[Setup and replay](Verification.md#replay-the-proofs) · [Recorded checks and digests](Verification.md#release-checks-on-windows)

Recorded proof SHA-256  `266c8d916415d5249eae6315fb783dcb7332aa5d1aefa89dd1a28a5529e6ef21`

```sh
lake build DulacOmin
lake env lean Audit.lean
```

### root-ln

The [LN audit](../SharpLNAudit.lean) checks the root declarations. The [export manifest](sharp-ln-targets.txt) selects by theorem name.

To replay, follow the export commands for `ln-exponential.ndjson` in the guide. The two commands below build and audit only.

[Setup and replay](SharpLN.md#reproduce-the-checks) · [Recorded checks and digests](SharpLN.md#reproduce-the-checks)

Recorded proof SHA-256  `488940bfdf7017849248f49398d83d537bdbdc9d6eb1a73917977e4989732013`

```sh
lake build SharpLN
lake env lean SharpLNAudit.lean
```

### standalone-kneser

17 type checks, 49 proof targets, isolated challenge, comparison of definitions and two mutation controls.

Needs `leanexport`, `leanchecker`, `lean4lean` and `nanoda_bin`. Use the pinned environment in `lean/`. The receipt distinguishes the digests expected by the standalone release from those of its checked run.

[Setup and replay](../papers/kneser/README.md#standalone-lean-project) · [Recorded checks and digests](../papers/kneser/checks/checked.json)

Release specification SHA-256  `cf71a0f6134c9cd58941ba39f8730e329f924412bbd0769485dce62697aa6a6d`

Release proof SHA-256  `d5adb195e18e3adf9b785d57fcd6c755a781f68bcb599611ae4056cb51d4cb57`

```sh
cd papers/kneser
python check_sources.py --restore-helpers
cd lean
python CrossCheck/cache.py
lake --no-cache --fail-fast build Short
lake env python CrossCheck/crosscheck.py --expect-release
lake env python CrossCheck/controls.py
```

### standalone-sphere

39 type comparisons, 105 proof targets, independent question definitions and six mutation controls.

Extraction needs a fresh destination. Use the pinned tool versions in the receipt. It records separate statement and proof exports and the six checker modes. Some modes share code.

[Setup and replay](../papers/speissegger/README.md#standalone-lean-project) · [Recorded checks and digests](../papers/speissegger/anc/README.txt)

Recorded specification SHA-256  `3e0d119c443e89ea9e93e9e00c82caea902a840eb20e55a6c1f40840760fbe50`

Recorded proof SHA-256  `54cfcf6be4312bb336a5854343d37f0011ff0500750ddc6c52b38350823d5d2e`

```sh
cd papers/speissegger/anc
python ../checks/check_package.py
python extract.py speissegger
cd speissegger/lean
lake build
python ../../check_methods.py --all-checkers
python ../../check_method_controls.py
```

To maintain this page edit [the claim list](claims.json) and run [`python scripts/proof_guide.py`](../scripts/proof_guide.py).
