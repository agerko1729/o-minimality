# Lean proofs for algebraic periods

[PDF](../paper.pdf) · [LaTeX](../paper.tex) · [Calculator](../README.md#calculate-a-bound) · [Detailed proof guide](../../../docs/SharpPeriods.md) · [Claims and checks](../../../docs/Claims.md#algebraic-periods) · [Build instructions](#rebuild-and-replay)

[`SharpPeriods.theorem11`](PeriodTheorem11.lean) proves Theorem 1.1 for the real field with single-valued scalar algebraic periods. It chooses **one filtration and one component exponent function** before the presentation, the initial cycle and the polynomial test. It gives effective sharp o-minimality and cylindrical cell decomposition in that same language.

For the scalar theorem, use `review-sharp-periods` in the [check instructions](#rebuild-and-replay). The import closure of `PeriodTheorem11` contains 2,425 of the 5,597 modules in this directory, counting the theorem module itself. [PeriodResults](PeriodResults.lean) also imports the other 3,172, including the mixed Hodge and boundary results.

## Guides by topic

For the main theorem, start with the [three definitions and two Lean examples](#what-to-check-first). To find a particular import, search the [alphabetical module index](guides/modules.md). Each topic guide groups the results by the question they answer. Expand a note for the hypotheses, proof and source files.

**The scalar theorem**

- [Scalar periods and quantitative bounds](guides/periods.md) — Which graphs belong to the language, and what data give a numerical bound?
- [Betti and de Rham comparison for pairs](guides/comparison.md) — Why does evaluating a section of the bundle recover an integral on the original pair?

**Filtrations on cohomology and behavior at the boundary**

- [Curve periods, polarizations and moving points](guides/curves.md) — What do punctures and marked points contribute to the periods of a curve?
- [Deligne filtrations on pairs and families](guides/deligne.md) — When can the weight and Hodge filtrations be constructed from the geometry of the fibers?
- [Mixed Hodge structures and their limits](guides/hodge.md) — Given filtrations on the Betti groups, when do they define an algebraic variation and a mixed structure at a limit?
- [Specialization and boundary tests](guides/boundary.md) — How are the two admissibility conditions tested, and for which families are both proved?

## What to check first

1. [`GeometricScalar.language`](PeriodGeometricScalar/Graphs.lean) specifies the graphs allowed in formulas. A generator evaluates an algebraic section against a transported homology class. Its value must agree along all paths in the chosen semialgebraic domain to the same endpoint. The class may have monodromy.
2. [`Common.Sharp`](PeriodCommon/Restricted.lean) requires the filtration to cover exactly the definable sets of the language. A graph’s label in the language gives no estimate of its sharp cost.
3. [`LocalPeriods.FullConclusion`](PeriodLocalPeriods/Results.lean) fixes the filtration `B` and exponent function `G`. [`Realized.Results`](PeriodRealized/Estimates.lean) gives the estimates for explicit presentations with both `periodFormat` and the 630-iteration bound.

The first example extracts the manuscript’s graph and zero bounds. The second passes to the language allowing every regular realization of the relative rational system.

```lean
import PeriodTheorem11

open SharpPeriods

#print axioms theorem11

example : ∃ B G, Common.Sharp Rper B G ∧ Realized.Results B G (Counts.upper 630) := by
  obtain ⟨B, G, h, _, bounds, _⟩ := theorem11.1
  exact ⟨B, G, h, bounds⟩

example : Realized.Conclusion PerversePeriods.periods := by
  rw [← GeometricLanguage.perverse]
  exact LocalPeriods.FullConclusion.realized theorem11.1
```

## Two steps in the scalar theorem

**Identify the geometric graphs.** For a [pair with a closed marking](PeriodGeometricPeriods/Image.lean), restrict to a smooth stratum of complex dimension $s$. [Stability](PeriodRelativeBettiLocal/Stable.lean) holds for local products of pairs or by integral relative homology tests over neighborhoods and paths in all degrees. Form the [relative direct image](PeriodRelativeBettiRational/Derived.lean) after restriction. The perverse layer in degree $k+s$ is the local system of degree-$k$ relative cohomology shifted by $s$. The [canonical construction](PeriodRelativeBettiRealization/Canonical.lean) realizes it by an algebraic flat bundle with regular singularities at infinity. All regular realizations give the same scalar graphs.

[`GeometricLanguage.verified`](PeriodGeometricLanguage/Theorem.lean) shows that scalar periods and absolutely convergent semialgebraic parameter integrals generate the same definable sets. [Smooth locally trivial affine families](guides/periods.md#periodgeometricproducts) already suffice. These qualitative equivalences give no cost for converting an arbitrary singular pair into a diagram.

**Bound the cost of a presentation.** The estimates require [closed or relative forms](guides/periods.md#periodintrinsic), a [finite diagram with a cocycle](PeriodDiagramAtlas.lean), or a [real-valued semialgebraic integrand](PeriodTemplates/Tree.lean). The budgets include all coefficient maps and [branch restrictions](guides/periods.md#perioddomains). The integral estimate covers the absolute convergence locus and the graph there.

Lean derives [equations for weighted moments](../../../docs/SharpPeriods.md#flat-equations-for-weighted-volumes), bounds their [integer coefficients](PeriodHeight/Theorem.lean), and uses [nilpotence modulo primes](PeriodBridge/Arithmetic.lean) to control singularities. [Lemma 4.2](../paper.pdf#page=21) explains these equations. For differentiation the paper uses a local flow and Lean estimates the error after smoothing the density. For regularity the paper invokes Katz and Lean analyzes the system at the boundary. [§4.9](../paper.pdf#page=32) explains the different choices of degree scale.

## Polydisc and Legendre languages

[`Boxes.proposition_2_1`](PeriodFiltration.lean) gives effective polynomial component bounds for the polydisc language with exponentiation. The proof uses the [log-Noetherian theorem](../../../SharpLN/MainTheorem.lean).

### From tuples to all expressions

[`Boxes.Tuple`](PeriodBoxes.lean) records a bounded holomorphic extension and polynomial differential rules. [`Tuple.presentation`](PeriodChains.lean) supplies the chain used to bound its graph. A [change of degree scale](PeriodFiltration.lean) works for all expressions, including nested unions and intersections.

### Decomposition inside each language

[`Boxes.sharp_reducts`](PeriodFiltration.lean) and [`Sharp.cells_in`](PeriodBoundaries.lean) give cells and boundary graphs expressible in the smaller language. The proof [orders the boundary heights](PeriodWalls.lean) and [inducts on dimension](PeriodCells.lean). This establishes the application of Lemma 2.2 to these languages. For the general implication from effective sharpness the manuscript invokes [Binyamini, Novikov and Zak](https://arxiv.org/abs/2209.10972v2).

### The elliptic integral

[`Legendre.oval_eq`](../../../SharpPeriods/Legendre.lean) identifies the two-sheet integral with $4q\,\mathrm K(v)$ for $0<v<1$. A [constant weighted Wronskian](../../../SharpPeriods/LegendreReflection.lean) and [five Euler equations](../../../SharpPeriods/LegendreChain.lean) give two endpoint charts.

For $v=p(t)$ and weight $q(t)$ of degrees at most $d\ge1$, [`Legendre.graph_cost`](../../../SharpPeriods/LegendreCost.lean) gives the analytic cost $(11,4d+8)$. [`Review.geometric_legendre`](../checks/ScopeCheck.lean) retains this cost in every compatible geometric filtration and includes the full main theorem. `Review.legendre_zero_bound` gives one exponent for all substitutions, weights and tests. The separate [arithmetic proof](../oval/Oval.lean) sums the bounds of [§2.4](../paper.pdf#page=9) and computes 107 and 2,358,251. `LegendreOval.upper` and `example107` require `Inputs`. The global decomposition, graph count, exceptional cases, sharp order and Pfaffian comparison still require the written proof. [`Boxes.ovalFamily_cost`](PeriodFamilies.lean) handles semialgebraic substitutions with several real parameters.

[LegendreComparison.on_branch](../oval-rolle/RolleComparison.lean) pulls back the Picard–Fuchs equation for the actual elliptic integral. On one open interval with $0<p<1$ and $p'q\ne0$, put $g=y/q$ and $u=p(1-p)/p'$. Assume $p$, $g$ and $ug'$ are differentiable there. If the residual $(ug')'-p'g/4$ has $n$ zeros, there are at most $n+2$ intersections at any fixed level $g=4c\,\mathrm K(p)$. If the residual vanishes throughout, the intersection set is either the whole interval or has at most one point.

[PlaneBezout.bounded](../oval-rolle/PlaneBezout.lean) bounds the number of distinct common real zeros of relatively prime bivariate polynomials by the product of the total degrees, assuming the first polynomial is nonzero. Interpolate on an arbitrary finite subset in sufficiently large degree. The kernel of evaluation contains every difference $Pa-Qb$ of the chosen degree. The relations $(a,b)=(Qc,Pc)$ and the triangular monomial count give the bound by rank-nullity. Hence the whole set is finite.

For one irreducible polynomial $Q$ of degree at most $m$, [LegendreComparison.critical](../oval-rolle/RolleComparison.lean) counts $Q=Q_y=0$ when $Q_y$ is a nonzero polynomial. For the regular part, supply $k$ differentiable graphs $y(t)$ over open intervals on which $Q=0$, $0<p<1$ and $Q_y p_t q\ne0$. The graphs must be disjoint in the plane. The input polynomials $p,q$ have total degree at most $d$ and $p_y=0$. Writing $D=Q_y\partial_t-Q_t\partial_y$ gives the derivative $D/Q_y$ along every graph. `certificate` computes a single polynomial of degree at most $5d+3m-5$ whose zeros there coincide with the residual zeros. `pieces` bounds their total by $m(5d+3m-5)$ and the intersection total by $m(5d+3m-5)+2k$ unless $Q$ divides this polynomial. In the divisible case each level set is the full interval or has at most one point. The levels may differ across graphs.

From the root, use the [module driver](../../../scripts/check_modules.py) with the
[pinned packages](../../../lake-manifest.json) and [Lean toolchain](../../../lean-toolchain).
It builds both files with their required imports, audits the [eight closed targets](../oval-rolle/targets.txt)
and rechecks the two modules against their compiled imports.

~~~sh
python scripts/check_modules.py RolleComparison
~~~

### Partition lower bound

[`partition_lower_bound`](../../../SharpPeriods/Partition.lean) gives at least $2^{2^k}$ classes for the common cylindrical partition of a quadratic example with $k+2$ slots. [`partition_exists`](PeriodPartitions.lean) proves such partitions exist. The lower bound concerns this way of partitioning the coefficient space. It gives no lower bound on the optimal cost of a period graph.

## Mixed Hodge structures

The scalar theorem requires no weight or Hodge filtration as input. Three distinct questions arise when these filtrations matter.

- **Prescribed flags on a smooth stratum.** The [realization criterion](guides/hodge.md#periodhodgearcs), [equivalence of categories](guides/hodge.md#periodmixedequivalence) and [strictness results](guides/hodge.md#periodmixedstalks) concern graded-polarized data satisfying the stated smoothness and extension conditions.
- **Intrinsic flags.** Lean constructs them [on curve pairs in every degree](guides/deligne.md#perioddelignecurves). In relative degree one on a separated finite-type pair, [curve tests](guides/curves.md#periodcurvepullbacks) give candidate flags and a rank criterion for existence.
- **Behavior at the boundary.** The [disc tests](guides/boundary.md#periodboundarymixed) impose two further requirements on a graded-polarized variation. The extended double grades must be locally free and the relative monodromy filtration must exist. The [geometric cases](../../../docs/SharpPeriods.md#when-both-tests-are-proved) include isotrivial curves with moving markings and affine families with rational curve fibers after stratification.

The general rank equality and Saito’s general mixed direct-image construction remain unproved in Lean. The [mixed results](guides/hodge.md#periodsaitoresults) and [geometric results](guides/periods.md#periodgeometricresults) link each grouped statement to its proof. See also the [extension by triangular differential systems](../../../docs/SharpPeriods.md#triangular-systems-over-periods).

## Rebuild and replay

Use Python 3.11+, the [repository toolchain](../../../lean-toolchain), the [pinned packages](../../../lake-manifest.json), `leanexport` and `leanchecker`. Run from the repository root.

~~~sh
python scripts/check_extensions.py periods --replay
python scripts/check_extensions.py sharp-periods --replay
python scripts/check_extensions.py review-sharp-periods --replay
~~~

These commands check the [root library](../../../docs/period-targets.txt), the [supplement](targets.txt) and the [main theorem with the Legendre checks](../checks/targets.txt), respectively. [`PeriodResults`](PeriodResults.lean) imports the supplement. The [audit](../../../scripts/AuditAdditions.lean) checks imports, targets and transitive axiom dependencies. See the [verification record](../../../docs/SharpPeriods.md#verification) for the scope of each replay and the requirements for independent kernels.

For §4.8, use `python scripts/check_extensions.py example-periods --replay`.
The [two targets](../examples/targets.txt) check the
[marked logarithm](../examples/MarkedLogExample.lean) by the real-integral
route. See [all checks by claim](../../../docs/Claims.md#algebraic-periods)
for expected digests and omitted assertions.

## Maintaining the guides

Add a module note to the relevant topic and link to it from the [index](guides/modules.md). Use the lowercase import name for its anchor. For a module without a note, link directly to the Lean file. Stage new paths and run `python scripts/check_docs.py` at the repository root to [check the index and local links](../../../scripts/check_docs.py). This check needs Python and Git only.
