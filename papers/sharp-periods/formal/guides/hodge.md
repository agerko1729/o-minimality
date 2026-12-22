# Mixed Hodge structures and their limits

[Guides by topic](../README.md#guides-by-topic) · [Module index](modules.md) · [Proof of Theorem 1.1](../../../../docs/SharpPeriods.md)

[Theorem 1.1](#periodmixedlanguage) does not require a mixed Hodge structure on every algebraic pair. To work with mixed structures on a smooth stratum, distinguish two questions. Can specified Betti filtrations be realized by algebraic subbundles? If the filtrations are unknown, do [comparisons with known systems](#periodsaitodiagrams) determine them?

For a graded-polarizable variation, the [disc criterion](#periodschmiddisc) relates admissibility to the existence of a unique limiting mixed Hodge structure on nearby cohomology. The limit uses the specialized Hodge filtration and the relative monodromy weights. Each original weight step must be a substructure.

## Topics

Expand a module for selected results, hypotheses and source links. **Full note** links to the unabridged discussion. The Lean source specifies the complete hypotheses.

- [Betti transport and period functions](#betti-transport-and-period-functions)
- [Algebraicity of the two filtrations](#algebraicity-of-the-two-filtrations)
- [Graded polarizations and local monodromy](#graded-polarizations-and-local-monodromy)
- [Comparison of regular realizations](#comparison-of-regular-realizations)
- [Constructing filtrations from comparison maps](#constructing-filtrations-from-comparison-maps)
- [Existence of relative monodromy](#existence-of-relative-monodromy)
- [Tate and rationally split variations](#tate-and-rationally-split-variations)
- [The pure limit in one variable](#the-pure-limit-in-one-variable)
- [From pure grades to a mixed limit](#from-pure-grades-to-a-mixed-limit)
- [Primitive polarization and bounds for monodromy](#primitive-polarization-and-bounds-for-monodromy)
- [Weights on nearby and vanishing cycles](#weights-on-nearby-and-vanishing-cycles)
- [Substructures and exactness of limits](#substructures-and-exactness-of-limits)
- [Detecting admissibility on ordinary fibers](#detecting-admissibility-on-ordinary-fibers)

## Betti transport and period functions

To see how the Gauss–Manin connection differentiates an integral, begin with [periods of transported cycles](#periodvariation). For a smooth pair in degree one, [local holomorphic primitives](#periodrelativepotential) realize classes in the first Hodge step as cocycles on continuous edges.

<a name="periodvariation"></a>

<details>
<summary>Periods and the intrinsic Gauss–Manin connection · <code>PeriodVariation</code></summary>

[Lean source](../PeriodVariation.lean) · [Supporting files](../PeriodVariation/) · `SharpPeriods.Variation`

`horizontal` proves the holomorphic linear system for the
actual integrals of a finite system of intrinsic classes and
any parallel Betti class. The entries of the system come
from `FormalConnection.gauss` on relative cohomology.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/hodge.md#periodvariation)

</details>

<a name="periodhodgecomparison"></a>

<details>
<summary>Horizontal transport in Betti coordinates · <code>PeriodHodgeComparison</code></summary>

[Lean source](../PeriodHodgeComparison.lean) · [Supporting files](../PeriodHodgeComparison/)

[Closed](../PeriodHodgeComparison/Closed.lean) characterizes the horizontal kernel by the connection equations. [Frame](../PeriodHodgeComparison/Frame.lean) and [Transport](../PeriodHodgeComparison/Transport.lean) track the primal and dual identifications. [Branches](../PeriodHodgeComparison/Branches.lean) evaluates algebraic sections against transported cycles and [Monodromy](../PeriodHodgeComparison/Monodromy.lean) compares local monodromy.

</details>

<a name="periodhodgesheaf"></a>

<details>
<summary>Horizontal sheaves and stalks · <code>PeriodHodgeSheaf</code></summary>

[Lean source](../PeriodHodgeSheaf.lean) · [Supporting files](../PeriodHodgeSheaf/)

[System](../PeriodHodgeSheaf/System.lean) and [Stalks](../PeriodHodgeSheaf/Stalks.lean) recover fibers from germs of flat sections. [Equivalence](../PeriodHodgeSheaf/Equivalence.lean) lifts compatible fiber maps to sheaf isomorphisms. [Derived](../PeriodHodgeSheaf/Derived.lean) and [Underlying](../PeriodHodgeSheaf/Underlying.lean) recover the leading comparison on stalks. The [analytic complex](comparison.md#periodanalyticdr) realizes this comparison for actual connections.

</details>

<a name="periodhodgesystem"></a>

<details>
<summary>Variations in flat coordinates · <code>PeriodHodgeSystem</code></summary>

[Lean source](../PeriodHodgeSystem.lean) · [Supporting files](../PeriodHodgeSystem/)

[Germs](../PeriodHodgeSystem/Germs.lean) and [FlatWeights](../PeriodHodgeSystem/FlatWeights.lean) describe local systems and their weight spaces. [Quotients](../PeriodHodgeSystem/Quotients.lean), [Holomorphic](../PeriodHodgeSystem/Holomorphic.lean) and [Charts](../PeriodHodgeSystem/Charts.lean) pass from compatible local Hodge data to the variation used in the monodromy argument.

</details>

<a name="periodrelativepotential"></a>

<details>
<summary>Holomorphic singular cocycles for relative Hodge classes · <code>PeriodRelativePotential</code></summary>

[Lean source](../PeriodRelativePotential.lean) · [Supporting files](../PeriodRelativePotential/)

On any smooth separated quasicompact complex variety with a smooth closed marking, every degree-one relative class in the intrinsic first Hodge step has a singular cocycle whose values on small edges are differences of a local holomorphic primitive. The formula works on ordinary continuous edges. The construction corrects a Kronecker cocycle by a coboundary. A marked face of the Čech complex forces the correcting function to be zero along the marking, so the correction preserves the relative Betti class.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/hodge.md#periodrelativepotential)

</details>

## Algebraicity of the two filtrations

A [rational weight step](#periodhodgeweights) must be parallel. For a holomorphically varying Hodge step, test algebraicity by [definability of ratios of minors](#periodhodgeflags) or by [holomorphic extension in projective coordinates on arcs](#periodhodgearcs). Then check Griffiths transversality.

<a name="periodhodgeweights"></a>

<details>
<summary>Algebraizing rational weight flags · <code>PeriodHodgeWeights</code></summary>

[Lean source](../PeriodHodgeWeights.lean) · [Supporting files](../PeriodHodgeWeights/)

In any regular realization on a smooth Betti stratum, [HodgeWeights.verified](../PeriodHodgeWeights/Theorem.lean) identifies parallel rational subspaces after complexification with unique algebraic subbundles stable under differential operators and having rational fibers.

[PeriodHodgeWeights/Quotients](../PeriodHodgeWeights/Quotients.lean) · [PeriodHodgeWeights/Determinant](../PeriodHodgeWeights/Determinant.lean) · [PeriodHodgeWeights/Minors](../PeriodHodgeWeights/Minors.lean) · [PeriodHodgeWeights/Holomorphic](../PeriodHodgeWeights/Holomorphic.lean) · [PeriodHodgeWeights/Simplex](../PeriodHodgeWeights/Simplex.lean) · [PeriodHodgeWeights/Regular](../PeriodHodgeWeights/Regular.lean) · [PeriodHodgeWeights/Ratio](../PeriodHodgeWeights/Ratio.lean) · [PeriodHodgeWeights/Vectors](../PeriodHodgeWeights/Vectors.lean) · [PeriodHodgeWeights/Tiles](../PeriodHodgeWeights/Tiles.lean) · [PeriodHodgeWeights/Operators](../PeriodHodgeWeights/Operators.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/hodge.md#periodhodgeweights)

</details>

<a name="periodhodgeflags"></a>

<details>
<summary>Hodge flags on a geometric period stratum · <code>PeriodHodgeFlags</code></summary>

[Lean source](../PeriodHodgeFlags.lean) · [Supporting files](../PeriodHodgeFlags/)

[HodgeFlags.verified](../PeriodHodgeFlags/Theorem.lean) characterizes algebraic subbundles by [Step](../PeriodHodgeFlags/Criterion.lean). In local algebraic frames take the maximal minors of a basis of the subspace. These projective coordinates need local holomorphic lifts and definable ratios. The subspaces may vary under parallel transport.

[PeriodHodgeFlags/Frame](../PeriodHodgeFlags/Frame.lean) · [periodhodgecoordinates](#periodhodgecoordinates) · [PeriodHodgeFlags/Normalization](../PeriodHodgeFlags/Normalization.lean) · [PeriodHodgeFlags/Bundle](../PeriodHodgeFlags/Bundle.lean) · [PeriodHodgeFlags/Frames](../PeriodHodgeFlags/Frames.lean) · [PeriodHodgeFlags/Probe](../PeriodHodgeFlags/Probe.lean) · [PeriodHodgeFlags/Transverse](../PeriodHodgeFlags/Transverse.lean) · [PeriodHodgeFlags/Operators](../PeriodHodgeFlags/Operators.lean) · [PeriodHodgeFlags/Transfer](../PeriodHodgeFlags/Transfer.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/hodge.md#periodhodgeflags)

</details>

<a name="periodhodgecoordinates"></a>

<details>
<summary>Algebraization of projective coordinates · <code>PeriodHodgeCoordinates</code></summary>

[Lean source](../PeriodHodgeCoordinates.lean) · [Supporting files](../PeriodHodgeCoordinates/)

On a smooth affine complex chart with étale coordinates, assume local holomorphic lifts of projective coordinates and definability of all their ratios in the auxiliary analytic structure, extending by zero where the denominator vanishes. [HodgeCoordinates.verified](../PeriodHodgeCoordinates/Theorem.lean) gives regular homogeneous coordinates locally in the Zariski topology.

[PeriodHodgeCoordinates/Regular](../PeriodHodgeCoordinates/Regular.lean) · [PeriodHodgeCoordinates/Poles](../PeriodHodgeCoordinates/Poles.lean) · [PeriodHodgeCoordinates/Lines](../PeriodHodgeCoordinates/Lines.lean) · [PeriodHodgeCoordinates/Sheets](../PeriodHodgeCoordinates/Sheets.lean) · [PeriodHodgeCoordinates/Column](../PeriodHodgeCoordinates/Column.lean) · [PeriodHodgeCoordinates/Detection](../PeriodHodgeCoordinates/Detection.lean) · [PeriodHodgeCoordinates/Expansion](../PeriodHodgeCoordinates/Expansion.lean) · [PeriodHodgeCoordinates/Krull](../PeriodHodgeCoordinates/Krull.lean) · [PeriodHodgeCoordinates/Division](../PeriodHodgeCoordinates/Division.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/hodge.md#periodhodgecoordinates)

</details>

<a name="periodhodgeroots"></a>

<details>
<summary>Simultaneous roots on a ramified curve · <code>PeriodHodgeRoots</code></summary>

[Lean source](../PeriodHodgeRoots.lean) · [Supporting files](../PeriodHodgeRoots/)

[Theorem](../PeriodHodgeRoots/Theorem.lean) proves `SharpPeriods.HodgeRoots.enumerate`.
Given the rational coefficient functions of a monic polynomial
of degree $m$, it lists all roots with multiplicities as meromorphic
germs after the substitution $z\mapsto z^e$. The polynomial identity
holds on a punctured neighborhood of zero. The closed certificate is
`SharpPeriods.HodgeRoots.verified`.

[PeriodHodgeRoots/Regular](../PeriodHodgeRoots/Regular.lean) · [PeriodAlteration/Roots](../PeriodAlteration/Roots.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/hodge.md#periodhodgeroots)

</details>

<a name="periodhodgecurves"></a>

<details>
<summary>Testing projective coordinates on complex lines · <code>PeriodHodgeCurves</code></summary>

[Lean source](../PeriodHodgeCurves.lean) · [Supporting files](../PeriodHodgeCurves/)

[The closed statement](../PeriodHodgeCurves/Theorem.lean) is `HodgeCurves.verified`.
It uses étale coordinates on a smooth affine chart. Over a dense
principal open, the [étale table](periods.md#periodrationaletale)
interpolates the values of a function on the finitely many sheets.
This reduces the algebraicity test for a holomorphic projective
field to a boundary condition in one complex variable.

[PeriodHodgeCurves/Boundary](../PeriodHodgeCurves/Boundary.lean) · [PeriodHodgeCurves/Line](../PeriodHodgeCurves/Line.lean) · [PeriodHodgeCurves/Projective](../PeriodHodgeCurves/Projective.lean) · [PeriodHodgeCurves/Cover](../PeriodHodgeCurves/Cover.lean) · [PeriodHodgeCurves/Sheets](../PeriodHodgeCurves/Sheets.lean) · [PeriodHodgeCurves/Power](../PeriodHodgeCurves/Power.lean) · [periodhodgearcs](#periodhodgearcs) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/hodge.md#periodhodgecurves)

</details>

<a name="periodhodgearcs"></a>

<details>
<summary>Mixed comparison by holomorphic extension on arcs · <code>PeriodHodgeArcs</code></summary>

[Lean source](../PeriodHodgeArcs.lean) · [Supporting files](../PeriodHodgeArcs/)

[`HodgeArcs.verified`](../PeriodHodgeArcs/Theorem.lean) characterizes which prescribed
Betti Hodge data come from algebraic filtered left modules. On a
smooth affine chart write a varying subspace in Plücker coordinates
in an algebraic frame. Assume it is holomorphic. An arc into the
chart is meromorphic if its affine generator coordinates are
meromorphic germs at zero. The arc may escape the chart at zero.
The value assigned at the center is irrelevant.

[periodhodgeflags](#periodhodgeflags) · [PeriodHodgeArcs/Closure](../PeriodHodgeArcs/Closure.lean) · [PeriodHodgeArcs/Lines](../PeriodHodgeArcs/Lines.lean) · [PeriodHodgeArcs/Primitive](../PeriodHodgeArcs/Primitive.lean) · [PeriodHodgeArcs/Coordinates](../PeriodHodgeArcs/Coordinates.lean) · [PeriodHodgeArcs/Roots](../PeriodHodgeArcs/Roots.lean) · [periodhodgeroots](#periodhodgeroots) · [PeriodHodgeArcs/Branches](../PeriodHodgeArcs/Branches.lean) · [periodhodgecurves](#periodhodgecurves) · [PeriodHodgeArcs/Ratios](../PeriodHodgeArcs/Ratios.lean) · [PeriodHodgeArcs/Lift](../PeriodHodgeArcs/Lift.lean) · [PeriodHodgeArcs/Variation](../PeriodHodgeArcs/Variation.lean) · [periodmixedequivalence](#periodmixedequivalence) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/hodge.md#periodhodgearcs)

</details>

<a name="periodhodgebundles"></a>

<details>
<summary>Algebraic Hodge filtrations on a smooth scheme · <code>PeriodHodgeBundles</code></summary>

[Lean source](../PeriodHodgeBundles.lean) · [Supporting files](../PeriodHodgeBundles/) · `SharpPeriods.HodgeBundles.verified`

Start with a smooth complex scheme, a locally free sheaf of modules of finite type carrying a flat algebraic connection, and a comparison with a Betti system. The comparison identifies the fibers and the sheaf of local flat sections.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/hodge.md#periodhodgebundles)

</details>

<a name="periodmixedflags"></a>

<details>
<summary>Reconstructing both filtrations on a smooth stratum · <code>PeriodMixedFlags</code></summary>

[Lean source](../PeriodMixedFlags.lean) · [Supporting files](../PeriodMixedFlags/)

[The closed statement](../PeriodMixedFlags/Theorem.lean) is `MixedFlags.verified`. For a
relative Betti system prescribe a rational increasing flag $W$, a
decreasing complex flag $F$ and pure Hodge structures on the weight
quotients. Require graded polarizations and their flatness. The
Hodge steps on a quotient are defined by taking the image of
$W_i\cap F^p$ in $W_i/W_{i-1}$.

[PeriodMixedFlags/Criterion](../PeriodMixedFlags/Criterion.lean) · [periodhodgeflags](#periodhodgeflags) · [PeriodMixedFlags/Semicontinuity](../PeriodMixedFlags/Semicontinuity.lean) · [PeriodMixedFlags/Dimension](../PeriodMixedFlags/Dimension.lean) · [PeriodMixedFlags/Growth](../PeriodMixedFlags/Growth.lean) · [PeriodMixedFlags/Constancy](../PeriodMixedFlags/Constancy.lean) · [PeriodMixedFlags/Intersection](../PeriodMixedFlags/Intersection.lean) · [PeriodMixedFlags/Affine](../PeriodMixedFlags/Affine.lean) · [PeriodMixedFlags/Assembly](../PeriodMixedFlags/Assembly.lean) · [PeriodMixedFlags/Lift](../PeriodMixedFlags/Lift.lean) · [periodmixedstalks](#periodmixedstalks) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/hodge.md#periodmixedflags)

</details>

## Graded polarizations and local monodromy

For a variation with polarized grades, the [Hodge metric argument](#periodhodge) places the eigenvalues of local monodromy on the unit circle. An integral lattice gives quasi-unipotence. For [constant grades](#periodconstantgrades), follow the construction of parallel polarizations from forms on a single fiber of each path component.

<a name="periodhodgedecomposition"></a>

<details>
<summary>From Hodge filtrations to monodromy · <code>PeriodHodgeDecomposition</code></summary>

[Lean source](../PeriodHodgeDecomposition.lean) · [Supporting files](../PeriodHodgeDecomposition/)

[Pure](../PeriodHodgeDecomposition/Pure.lean) recovers a direct sum decomposition from the opposed Hodge filtrations. [Gram](../PeriodHodgeDecomposition/Gram.lean) and [Positive](../PeriodHodgeDecomposition/Positive.lean) give the projections and positivity on each grade. [Variation](../PeriodHodgeDecomposition/Variation.lean) applies the construction along a variation.

[Theorem](../PeriodHodgeDecomposition/Theorem.lean) proves `Hodge.Decomposition.verified`. For a given graded-polarizable bifiltered variation with an integral lattice, monodromy is quasi-unipotent. Regular singularity then gives rational exponents.

</details>

<a name="periodhodge"></a>

<details>
<summary>Borel monodromy for polarized variations · <code>PeriodHodge</code></summary>

[Lean source](../PeriodHodge.lean) · [Supporting files](../PeriodHodge/)

[Curvature](../PeriodHodge/Curvature.lean), [Schwarz](../PeriodHodge/Schwarz.lean) and [Borel](../PeriodHodge/Borel.lean) control the Hodge metric on the upper half-plane and place the eigenvalues of the period translation on the unit circle. [Integral](../PeriodHodge/Integral.lean) and [Monodromy](../PeriodHodge/Monodromy.lean) deduce quasi-unipotence for an integral system with polarized weight grades.

[Residue](../PeriodHodge/Residue.lean) and [Exponents](../PeriodHodge/Exponents.lean) relate logarithmic residues to monodromy. [`Hodge.verified`](../PeriodHodge.lean) collects the results. The [decomposition theorem](#periodhodgedecomposition) supplies the hypotheses from Hodge filtrations and graded polarizations.

</details>

<a name="periodrationalhodge"></a>

<details>
<summary>Rational weight grades and polarizations · <code>PeriodRationalHodge</code></summary>

[Lean source](../PeriodRationalHodge.lean) · [Supporting files](../PeriodRationalHodge/)

[`RationalHodge.verified`](../PeriodRationalHodge/Theorem.lean) compares a regular algebraic realization
of relative cohomology with the canonical one on the entire smooth stratum.
[Comparison](../PeriodRationalHodge/Comparison.lean) states the exact properties preserved by the
unique comparison. [Weights](../PeriodRationalHodge/Weights.lean) lists the additional hypotheses
on the supplied mixed structure. Each weight step is defined over the rational
Betti space, the graded conjugation fixes its rational points, and the
graded bilinear form takes rational values on them.

[PeriodRationalHodge/Grade](../PeriodRationalHodge/Grade.lean) · [PeriodRationalHodge/Fractions](../PeriodRationalHodge/Fractions.lean) · [PeriodRationalHodge/Naturality](../PeriodRationalHodge/Naturality.lean) · [PeriodRationalHodge/Fiber](../PeriodRationalHodge/Fiber.lean) · [PeriodRationalHodge/Form](../PeriodRationalHodge/Form.lean) · [PeriodRationalHodge/Uniform](../PeriodRationalHodge/Uniform.lean) · [PeriodTheorem11](../PeriodTheorem11.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/hodge.md#periodrationalhodge)

</details>

<a name="periodsaitopolarizations"></a>

<details>
<summary>The weight interval is a choice of presentation · <code>PeriodSaitoPolarizations</code></summary>

[Lean source](../PeriodSaitoPolarizations.lean) · [Supporting files](../PeriodSaitoPolarizations/)

`SharpPeriods.SaitoPolarizations.verified` proves an intrinsic necessary and sufficient criterion for a family of effective mixed structures on any stable geometric pair to have a graded-polarized realization. The chosen consecutive interval must contain all the weights. W must be parallel, F algebraic and transverse, and each intersection algebraic on every regular realization. Each weight grade must admit an integral polarization preserved along every Betti path.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/hodge.md#periodsaitopolarizations)

</details>

<a name="periodconstantgrades"></a>

<details>
<summary>Polarizations for constant graded pieces · <code>PeriodConstantGrades</code></summary>

[Lean source](../PeriodConstantGrades.lean) · [Supporting files](../PeriodConstantGrades/)

`SharpPeriods.ConstantGrades.verified` takes a geometric variation with polarizable graded fibers. If every loop acts trivially on the grades and every path respects the Hodge steps modulo lower weights, it constructs integral graded polarizations parallel over the base. The proof carries a form from one fiber in each path component. It proves path independence on the Betti quotients before choosing the forms. Transport on the entire mixed space can be nontrivial.

</details>

<a name="periodfinitehodge"></a>

<details>
<summary>Geometric systems of degree zero and finite monodromy · <code>PeriodFiniteHodge</code></summary>

[Lean source](../PeriodFiniteHodge.lean) · [Supporting files](../PeriodFiniteHodge/)

[`FiniteHodge.verified`](../PeriodFiniteHodge/Theorem.lean) constructs a pure rational
variation on every regular realization of degree-zero cohomology
of an algebraic pair. It has type (0,0). The bilinear form is the
sum of products on the path components disjoint from the boundary,
as constructed in [RelativeBetti.Zero](../PeriodRelativeBettiZero/Form.lean).
The form is integral without scaling, and the unique comparison with
the canonical algebraic realization preserves it.

[PeriodFiniteHodge/Transport](../PeriodFiniteHodge/Transport.lean) · [PeriodFiniteHodge/Invariant](../PeriodFiniteHodge/Invariant.lean) · [PeriodFiniteHodge/Bounds](../PeriodFiniteHodge/Bounds.lean) · [PeriodFiniteHodge/RankOne](../PeriodFiniteHodge/RankOne.lean) · [PeriodFiniteHodge/Filtration](../PeriodFiniteHodge/Filtration.lean) · [PeriodFiniteHodge/Polarization](../PeriodFiniteHodge/Polarization.lean) · [PeriodFiniteHodge/Results](../PeriodFiniteHodge/Results.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/hodge.md#periodfinitehodge)

</details>

## Comparison of regular realizations

The [canonical comparison](#periodmixedglobal) transports specified mixed data. For independently given filtrations, check [preservation on Betti fibers](#periodperversemorphisms) before invoking strictness on sections. The [equivalence of categories](#periodmixedequivalence) fixes the smooth base, shift and weight indices.

<a name="periodmixedcomparison"></a>

<details>
<summary>Transport of specified mixed Hodge data · <code>PeriodMixedComparison</code></summary>

[Lean source](../PeriodMixedComparison.lean) · [Supporting files](../PeriodMixedComparison/)

`SharpPeriods.MixedComparison.verified` compares two regular-singular algebraic realizations of the same relative Betti system on a smooth stratum. The first carries a specified `HodgeBundles.Bifiltered` and a graded polarization. The unique algebraic comparison transports these data to the second realization. In particular the second satisfies `GeometricPeriods.Image.Graded`.

[PeriodMixedComparison/Cohomology](../PeriodMixedComparison/Cohomology.lean) · [PeriodMixedComparison/Filtrations](../PeriodMixedComparison/Filtrations.lean) · [PeriodMixedComparison/Polarization](../PeriodMixedComparison/Polarization.lean) · [PeriodMixedComparison/Retractions](../PeriodMixedComparison/Retractions.lean) · [PeriodMixedComparison/Sections](../PeriodMixedComparison/Sections.lean) · [PeriodMixedComparison/Strict](../PeriodMixedComparison/Strict.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/hodge.md#periodmixedcomparison)

</details>

<a name="periodmixedglobal"></a>

<details>
<summary>Canonical comparison on a smooth Betti stratum · <code>PeriodMixedGlobal</code></summary>

[Lean source](../PeriodMixedGlobal.lean) · [Supporting files](../PeriodMixedGlobal/)

`SharpPeriods.MixedGlobal.verified` specializes filtered and derived comparison to the algebraic connection `GeometricGlobal.image P d`. The input consists of a relative pair with a stable Betti system, a regular-singular image of that system, a specified algebraic bifiltration, and specified graded Hodge structures satisfying the polarization and flatness laws. The canonical connection acquires the same mixed data.

[periodmixedcomparison](#periodmixedcomparison) · [comparison](comparison.md#periodanalyticcomparison) · [periods](periods.md#periodgeometricglobal) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/hodge.md#periodmixedglobal)

</details>

<a name="periodfilteredaction"></a>

<details>
<summary>Filtered left differential modules on the canonical realization · <code>PeriodFilteredAction</code></summary>

[Lean source](../PeriodFilteredAction.lean) · [Supporting files](../PeriodFilteredAction/)

`SharpPeriods.FilteredAction.verified` combines the [mixed comparison certificate](#periodmixedglobal) and the [specialization theorem](boundary.md#periodspecializationcategory). For a given relative pair on a smooth stratum, supply an image with its derived comparison, a left action inducing its connection, a filtered left module structure, and a graded polarization. The theorem accepts either of the following regularity inputs.

* The underlying connection satisfies the algebraic regular-singular curve test.
* The actual modules on an open cover arise on strata of a specialization category satisfying `SpecializationCategory.Operations`. This route derives the curve test, including at infinity.

[PeriodFilteredAction/Order](../PeriodFilteredAction/Order.lean) · [PeriodFilteredAction/Modules](../PeriodFilteredAction/Modules.lean) · [PeriodFilteredAction/Theorem](../PeriodFilteredAction/Theorem.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/hodge.md#periodfilteredaction)

</details>

<a name="periodperversemorphisms"></a>

<details>
<summary>Morphisms of geometric perverse realizations · <code>PeriodPerverseMorphisms</code></summary>

[Lean source](../PeriodPerverseMorphisms.lean) · [Supporting files](../PeriodPerverseMorphisms/)

[`PerverseMorphisms.verified`](../PeriodPerverseMorphisms/Theorem.lean) gives the comparison on
morphisms. Fix two algebraic pairs over the same smooth Betti stratum
and two [regular realizations](../PeriodRelativeBettiRealization/Realization.lean)
with the same shift. A morphism between their complexified rational
perverse layers lifts to a *unique* algebraic morphism linear for the
full left actions of differential operators. The comparison uses the
two given derived isomorphisms and the chain map on analytic forms.
It respects identity and composition.

[PeriodPerverseMorphisms/Dual](../PeriodPerverseMorphisms/Dual.lean) · [PeriodPerverseMorphisms/Solutions](../PeriodPerverseMorphisms/Solutions.lean) · [PeriodPerverseMorphisms/Derived](../PeriodPerverseMorphisms/Derived.lean) · [PeriodPerverseMorphisms/Perverse](../PeriodPerverseMorphisms/Perverse.lean) · [PeriodPerverseMorphisms/Layers](../PeriodPerverseMorphisms/Layers.lean) · [PeriodPerverseMorphisms/Bridge](../PeriodPerverseMorphisms/Bridge.lean) · [PeriodPerverseMorphisms/Stalks](../PeriodPerverseMorphisms/Stalks.lean) · [PeriodPerverseMorphisms/Descent](../PeriodPerverseMorphisms/Descent.lean) · [PeriodPerverseMorphisms/Intrinsic](../PeriodPerverseMorphisms/Intrinsic.lean) · [PeriodPerverseMorphisms/Mixed](../PeriodPerverseMorphisms/Mixed.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/hodge.md#periodperversemorphisms)

</details>

<a name="periodmixedstrictness"></a>

<details>
<summary>Strict comparison for mixed Hodge structures · <code>PeriodMixedStrictness</code></summary>

[Lean source](../PeriodMixedStrictness.lean) · [Supporting files](../PeriodMixedStrictness/)

[`MixedStrictness.verified`](../PeriodMixedStrictness/Theorem.lean) treats two independently
specified mixed structures whose integer weights agree in increasing
order. Their Hodge index ranges may differ. For two regular algebraic
realizations of the same relative Betti system, there is a unique strict
comparison exactly when the weight and Hodge filtrations of the first
are included in those of the second on Betti fibers. For the underlying
comparison, inclusions of the two filtrations on affine opens also
suffice. Strictness means equality on every open, including the induced
steps on graded pieces.

[PeriodMixedStrictness/Intersection](../PeriodMixedStrictness/Intersection.lean) · [PeriodMixedStrictness/Fiber](../PeriodMixedStrictness/Fiber.lean) · [PeriodMixedStrictness/Vanishing](../PeriodMixedStrictness/Vanishing.lean) · [PeriodMixedStrictness/Graded](../PeriodMixedStrictness/Graded.lean) · [PeriodMixedStrictness/Opposition](../PeriodMixedStrictness/Opposition.lean) · [PeriodMixedStrictness/Reduction](../PeriodMixedStrictness/Reduction.lean) · [PeriodMixedStrictness/Image](../PeriodMixedStrictness/Image.lean) · [PeriodMixedStrictness/Morphism](../PeriodMixedStrictness/Morphism.lean) · [PeriodMixedStrictness/Comparison](../PeriodMixedStrictness/Comparison.lean) · [periodrationalhodge](#periodrationalhodge) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/hodge.md#periodmixedstrictness)

</details>

<a name="periodmixedstalks"></a>

<details>
<summary>Strict comparison of algebraic sections · <code>PeriodMixedStalks</code></summary>

[Lean source](../PeriodMixedStalks.lean) · [Supporting files](../PeriodMixedStalks/)

[`MixedStalks.verified`](../PeriodMixedStalks/Theorem.lean) extends the [comparison of mixed morphisms](#periodperversemorphisms) from Betti fibers to algebraic sections. The source and target may be two different regular realizations of two different geometric systems, with given compatible integer weight indices. A rational morphism has a unique strict filtered lift exactly when it preserves the weight and Hodge flags on every Betti fiber.

[PeriodMixedStalks/Result](../PeriodMixedStalks/Result.lean) · [PeriodMixedStalks/Local](../PeriodMixedStalks/Local.lean) · [PeriodMixedStalks/Fiber](../PeriodMixedStalks/Fiber.lean) · [PeriodMixedStalks/Differentiation](../PeriodMixedStalks/Differentiation.lean) · [PeriodMixedStalks/Free](../PeriodMixedStalks/Free.lean) · [PeriodMixedStalks/Selector](../PeriodMixedStalks/Selector.lean) · [PeriodMixedStalks/Tests](../PeriodMixedStalks/Tests.lean) · [PeriodMixedStalks/Strict](../PeriodMixedStalks/Strict.lean) · [PeriodMixedStalks/Points](../PeriodMixedStalks/Points.lean) · [PeriodMixedStalks/Extension](../PeriodMixedStalks/Extension.lean) · [PeriodMixedStalks/Affine](../PeriodMixedStalks/Affine.lean) · [PeriodMixedStalks/Detection](../PeriodMixedStalks/Detection.lean) · [PeriodMixedStalks/Mixed](../PeriodMixedStalks/Mixed.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/hodge.md#periodmixedstalks)

</details>

<a name="periodmixedequivalence"></a>

<details>
<summary>Equivalence on one smooth stratum · <code>PeriodMixedEquivalence</code></summary>

[Lean source](../PeriodMixedEquivalence.lean) · [Supporting files](../PeriodMixedEquivalence/)

[`MixedEquivalence.verified`](../PeriodMixedEquivalence/Theorem.lean) proves an equivalence
of categories in Lean. Fix the base, the cohomological shift and
the weight indices. On both sides the stable pair may vary. Each
object includes graded-polarized data at the specified indices.
Even with valid indices, a given pair may admit no such object.
For example, the degree-zero cohomology of a point with empty
marking has rank one. A single weight of one would require a
nondegenerate alternating form on that line.

[PeriodMixedEquivalence/Objects](../PeriodMixedEquivalence/Objects.lean) · [periodmixedflags](#periodmixedflags) · [PeriodMixedEquivalence/Functors](../PeriodMixedEquivalence/Functors.lean) · [PeriodMixedEquivalence/Unit](../PeriodMixedEquivalence/Unit.lean) · [PeriodMixedEquivalence/Counit](../PeriodMixedEquivalence/Counit.lean) · [PeriodMixedEquivalence/Strict](../PeriodMixedEquivalence/Strict.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/hodge.md#periodmixedequivalence)

</details>

<a name="periodmixedinverseimage"></a>

<details>
<summary>Inverse images of specified smooth mixed structures · <code>PeriodMixedInverseImage</code></summary>

[Lean source](../PeriodMixedInverseImage.lean) · [Supporting files](../PeriodMixedInverseImage/)

`SharpPeriods.MixedInverseImage.verified` includes the
[transverse specialization certificate](boundary.md#periodtransversespecialization).
The inverse image comparison applies to any morphism between smooth complex bases
with compatible transport of their specified stable relative Betti systems.
Neither flatness of the morphism nor triviality of the bundles is required.

[PeriodMixedInverseImage/Comparison](../PeriodMixedInverseImage/Comparison.lean) · [PeriodMixedInverseImage/Subbundle](../PeriodMixedInverseImage/Subbundle.lean) · [PeriodMixedInverseImage/Categorical](../PeriodMixedInverseImage/Categorical.lean) · [PeriodMixedInverseImage/Strict](../PeriodMixedInverseImage/Strict.lean) · [PeriodMixedInverseImage/Grade](../PeriodMixedInverseImage/Grade.lean) · [PeriodMixedInverseImage/Polarization](../PeriodMixedInverseImage/Polarization.lean) · [PeriodMixedInverseImage/Integral](../PeriodMixedInverseImage/Integral.lean) · [PeriodMixedInverseImage/BaseChange](../PeriodMixedInverseImage/BaseChange.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/hodge.md#periodmixedinverseimage)

</details>

<a name="periodmixedlanguage"></a>

<details>
<summary>Theorem 1.1 with prescribed mixed Hodge data · <code>PeriodMixedLanguage</code></summary>

[Lean source](../PeriodMixedLanguage.lean) · [Supporting files](../PeriodMixedLanguage/)

[MixedLanguage.verified](../PeriodMixedLanguage/Theorem.lean) identifies individual generators for prescribed Betti flags via the canonical bundle. Starting with locally trivial smooth affine absolute periods, adjoining any selection from regular perverse realizations preserves the definable sets and sharp bounds.

[PeriodMixedLanguage/Graphs](../PeriodMixedLanguage/Graphs.lean) · [periodmixedflags](#periodmixedflags) · [PeriodMixedLanguage/Recover](../PeriodMixedLanguage/Recover.lean) · [PeriodMixedLanguage/Normalize](../PeriodMixedLanguage/Normalize.lean) · [PeriodMixedLanguage/Intrinsic](../PeriodMixedLanguage/Intrinsic.lean) · [PeriodMixedLanguage/Intermediate](../PeriodMixedLanguage/Intermediate.lean) · [comparison](comparison.md#periodalgebraicbundleintrinsic) · [periods](periods.md#periodgeometricproducts) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/hodge.md#periodmixedlanguage)

</details>

## Constructing filtrations from comparison maps

Start with a [single flat presentation](#periodsaitopresentations). For [several maps](#periodsaitodiagrams), test the combined kernel when their images span the unknown space, or the combined image when the maps separate points. In each case the test asks for a mixed substructure in a known direct sum.

<a name="periodmixedsubobjects"></a>

<details>
<summary>Substructures and strictness · <code>PeriodMixedSubobjects</code></summary>

[Lean source](../PeriodMixedSubobjects.lean) · [Supporting files](../PeriodMixedSubobjects/)

`MixedSubobjects.verified` characterizes a subspace carrying the induced mixed Hodge structure by stability under a canonical family of projections. The two Hodge flags are opposed on each weight grade. Projection onto a Hodge step uses the complementary sum of intersections of weight steps with steps of the opposite flag.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/hodge.md#periodmixedsubobjects)

</details>

<a name="periodmixedproducts"></a>

<details>
<summary>When finitely many comparisons determine both filtrations · <code>PeriodMixedProducts</code></summary>

[Lean source](../PeriodMixedProducts.lean) · [Supporting files](../PeriodMixedProducts/)

`SharpPeriods.MixedProducts.verified` takes a full integral lattice with no filtrations. It receives rational maps from known mixed structures whose images span the space. It maps rationally to known mixed structures by a family whose common kernel is zero. Each family is finite, with no uniformity assumptions on the spaces or weights.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/hodge.md#periodmixedproducts)

</details>

<a name="periodsaitopresentations"></a>

<details>
<summary>When a Betti presentation determines both filtrations · <code>PeriodSaitoPresentations</code></summary>

[Lean source](../PeriodSaitoPresentations.lean) · [Supporting files](../PeriodSaitoPresentations/)

`SharpPeriods.SaitoPresentations.verified` takes stable scheme pairs over the same smooth base. For a flat injection the exact criterion is rationality of the arrow and mixed opposition on its image in the known fibers. For a flat surjection use its kernel in the known fibers. Either criterion constructs the missing rational mixed structure. Any mixed structure compatible with the arrow coincides with this one. The formulas are inverse images under the injection and direct images under the surjection.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/hodge.md#periodsaitopresentations)

</details>

<a name="periodsaitopreimages"></a>

<details>
<summary>Ranks in a family of mixed inverse images · <code>PeriodSaitoPreimages</code></summary>

[Lean source](../PeriodSaitoPreimages.lean) · [Supporting files](../PeriodSaitoPreimages/)

`SharpPeriods.SaitoPreimages.verified` proves that any finite intersection of inverse images of the same simultaneous weight and Hodge step is an algebraic subbundle of locally constant rank. The target pairs carry effective ordinary variations. The source is a stable pair with a mixed structure on each fiber. Each flat map is a mixed morphism there. It is unnecessary to assume that the maps are injective, even jointly, or that the source already forms a variation.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/hodge.md#periodsaitopreimages)

</details>

<a name="periodsaitodiagrams"></a>

<details>
<summary>Canonical filtrations and both boundary tests from a Betti diagram · <code>PeriodSaitoDiagrams</code></summary>

[Lean source](../PeriodSaitoDiagrams.lean) · [Supporting files](../PeriodSaitoDiagrams/)

`SharpPeriods.SaitoDiagrams.verified` considers an arbitrary stable geometric pair over a smooth base. Its flat rational comparisons with known families can be jointly generating or jointly separating. No individual map has to be surjective or injective.

[periodsaitopreimages](#periodsaitopreimages) · [periodsaitojoint](#periodsaitojoint) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/hodge.md#periodsaitodiagrams)

</details>

<a name="periodsaitodescent"></a>

<details>
<summary>Descent for pointwise mixed structures · <code>PeriodSaitoDescent</code></summary>

[Lean source](../PeriodSaitoDescent.lean) · [Supporting files](../PeriodSaitoDescent/)

`SharpPeriods.SaitoDescent.verified` applies to any stable geometric pairs. A compatible comparison that is a mixed morphism on each rational stalk identifies both flags by strictness. On a proper surjective étale cover, an admissible graded-polarizable realization of the source structures yields one of the specified target structures. The target comparison need not be supplied. The proof uses the trace of the grade polarizations.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/hodge.md#periodsaitodescent)

</details>

## Existence of relative monodromy

For quasi-unipotent transport, compute the [logarithm per turn](#periodadmissiblelog) and apply the [finite test for existence](#periodadmissibleweights) to the original weights. If the logarithm vanishes on each grade, existence is equivalent to its [lowering weights by at least two](#periodadmissiblegraded).

<a name="periodrelativemonodromy"></a>

<details>
<summary>Relative monodromy over commutative rings · <code>PeriodRelativeMonodromy</code></summary>

[Lean source](../PeriodRelativeMonodromy.lean) · [Supporting files](../PeriodRelativeMonodromy/)

`SharpPeriods.RelativeMonodromy.verified` proves existence and uniqueness of the relative monodromy filtration for a nilpotent endomorphism when the initial finite weight filtration admits commuting projections. It allows arbitrary nondecreasing integer centers. In a second result, functoriality and uniqueness hold between any two objects having relative filtrations, without requiring projections.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/hodge.md#periodrelativemonodromy)

</details>

<a name="periodadmissibleweights"></a>

<details>
<summary>When does the relative monodromy filtration exist? · <code>PeriodAdmissibleWeights</code></summary>

[Lean source](../PeriodAdmissibleWeights.lean) · [Supporting files](../PeriodAdmissibleWeights/)

Let $N^n=0$ and let $0=W_0\subseteq\cdots\subseteq W_l=V$
be $N$-invariant, with nondecreasing integer centers $c_i$
on $W_{i+1}/W_i$. The [relative filtration](../PeriodRelativeMonodromy/Relative.lean)
must satisfy $N M_k\subseteq M_{k-2}$. On each weight quotient,
$N^r$ must induce an isomorphism from the grade of $M$ at
$c_i+r$ to the grade at $c_i-r$.

[PeriodAdmissibleWeights/Theorem](../PeriodAdmissibleWeights/Theorem.lean) · [PeriodAdmissibleWeights/Lift](../PeriodAdmissibleWeights/Lift.lean) · [PeriodAdmissibleWeights/Tower](../PeriodAdmissibleWeights/Tower.lean) · [PeriodAdmissibleWeights/Intersection](../PeriodAdmissibleWeights/Intersection.lean) · [PeriodAdmissibleWeights/Relative](../PeriodAdmissibleWeights/Relative.lean) · [PeriodAdmissibleWeights/Primitive](../PeriodAdmissibleWeights/Primitive.lean) · [PeriodAdmissibleWeights/Recover](../PeriodAdmissibleWeights/Recover.lean) · [PeriodAdmissibleWeights/Criterion](../PeriodAdmissibleWeights/Criterion.lean) · [PeriodAdmissibleWeights/Covariance](../PeriodAdmissibleWeights/Covariance.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/hodge.md#periodadmissibleweights)

</details>

<a name="periodadmissiblescalars"></a>

<details>
<summary>Changing coefficients in the relative monodromy criterion · <code>PeriodAdmissibleScalars</code></summary>

[Lean source](../PeriodAdmissibleScalars.lean) · [Supporting files](../PeriodAdmissibleScalars/)

[Theorem](../PeriodAdmissibleScalars/Theorem.lean) proves that extension of the coefficient field
preserves and reflects the existence of the relative filtration. Each
step is the span of the image of the corresponding step over the
original field. Its preimage is that original step.

[PeriodAdmissibleScalars/Contraction](../PeriodAdmissibleScalars/Contraction.lean) · [PeriodAdmissibleScalars/Reconstruction](../PeriodAdmissibleScalars/Reconstruction.lean) · [PeriodAdmissibleScalars/Expansion](../PeriodAdmissibleScalars/Expansion.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/hodge.md#periodadmissiblescalars)

</details>

<a name="periodadmissiblelog"></a>

<details>
<summary>The logarithm in the boundary monodromy test · <code>PeriodAdmissibleLog</code></summary>

[Lean source](../PeriodAdmissibleLog.lean) · [Supporting files](../PeriodAdmissibleLog/)

For local monodromy $T$ with $(T^e-1)^n=0$ and $e\gt 0$, put

$$N=\frac{1}{e}\sum_{j=0}^{n-1} \frac{(-1)^j}{j+1}(T^e-1)^{j+1}.$$

[The theorem](../PeriodAdmissibleLog/Theorem.lean) proves that $N$ is the nilpotent
logarithm of the unipotent part of $T$. In particular $T$ has
a [unique commuting factorization](../PeriodAdmissibleLog/Canonical.lean) into a
finite-order transformation and a unipotent one. The formula
[is independent](../PeriodAdmissibleLog/Normalized.lean) of $e$ and $n$, changes sign
under inversion and multiplies by $a$ on passing from $T$ to $T^a$.

[PeriodAdmissibleLog/Evaluation](../PeriodAdmissibleLog/Evaluation.lean) · [PeriodAdmissibleLog/Inverse](../PeriodAdmissibleLog/Inverse.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/hodge.md#periodadmissiblelog)

</details>

<a name="periodadmissibleoperator"></a>

<details>
<summary>Testing the logarithm with the original transport · <code>PeriodAdmissibleOperator</code></summary>

[Lean source](../PeriodAdmissibleOperator.lean) · [Supporting files](../PeriodAdmissibleOperator/)

For a characteristic-zero filtered vector space with transport `T`, take
any positive `e` with `(T^e-1)^n=0`. [Theorem](../PeriodAdmissibleOperator/Theorem.lean) gives
the finite [kernel lift test](#periodadmissibleweights) on
`T^e-1` for the relative filtration of `log(T^e)/e`, including its
formula and invariance under `T`.

[PeriodAdmissibleOperator/Perturb](../PeriodAdmissibleOperator/Perturb.lean) · [PeriodAdmissibleOperator/Lefschetz](../PeriodAdmissibleOperator/Lefschetz.lean) · [PeriodAdmissibleOperator/Maps](../PeriodAdmissibleOperator/Maps.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/hodge.md#periodadmissibleoperator)

</details>

<a name="periodadmissiblebetti"></a>

<details>
<summary>Relative monodromy at a geometric boundary · <code>PeriodAdmissibleBetti</code></summary>

[Lean source](../PeriodAdmissibleBetti.lean) · [Supporting files](../PeriodAdmissibleBetti/)

[Loop](../PeriodAdmissibleBetti/Loop.lean) takes the original rational stalk of the derived
relative Betti image. It uses transport determined by restriction to
the endpoints of the pullback of the pair over a path. The operator
is the logarithm of the unipotent part per turn. `C2` denotes the
existence of its relative monodromy filtration for the specified
rational parallel weights. [Disc](../PeriodAdmissibleBetti/Disc.lean) gives a necessary and
sufficient finite subspace test and the unique answer. The complex
answer is obtained by extending scalars at every step.

[PeriodAdmissibleBetti/Generator](../PeriodAdmissibleBetti/Generator.lean) · [PeriodAdmissibleBetti/Analytic](../PeriodAdmissibleBetti/Analytic.lean) · [PeriodAdmissibleBetti/Boundary](../PeriodAdmissibleBetti/Boundary.lean) · [PeriodAdmissibleBetti/Pure](../PeriodAdmissibleBetti/Pure.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/hodge.md#periodadmissiblebetti)

</details>

<a name="periodadmissiblegraded"></a>

<details>
<summary>Monodromy trivial on the weight quotients · <code>PeriodAdmissibleGraded</code></summary>

[Lean source](../PeriodAdmissibleGraded.lean) · [Supporting files](../PeriodAdmissibleGraded/)

Suppose that the nilpotent operator $N$ induces zero on
each weight quotient. [The theorem](../PeriodAdmissibleGraded/Theorem.lean) gives

$$M(N,W)\ \text{exists}\quad\Longleftrightarrow\quad N W_k\subseteq W_{k-2}\quad(\forall k).$$

Here $W_k$ uses [integer weight labels](../PeriodAdmissibleGraded/Levels.lean). When the
condition holds, [the filtration](../PeriodAdmissibleGraded/Drop.lean) is $W$ itself.
This includes [weights spaced by at least two](../PeriodAdmissibleGraded/Spacing.lean),
such as distinct even weights, if $N$ vanishes on the quotients.

[PeriodAdmissibleGraded/Plane](../PeriodAdmissibleGraded/Plane.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/hodge.md#periodadmissiblegraded)

</details>

## Tate and rationally split variations

For [Hodge–Tate data](#periodadmissibletate), the relative monodromy filtration is the original weight filtration. Freeness must still be proved, for example using an [adapted logarithmic frame](#periodlogarithmicflags). In any Hodge type, [rational Hodge retractions](#periodsaitosplit) onto all weight steps on each fiber suffice for both tests.

<a name="periodtatevariation"></a>

<details>
<summary>Constructing a polarized mixed Tate variation · <code>PeriodTateVariation</code></summary>

[Lean source](../PeriodTateVariation.lean) · [Supporting files](../PeriodTateVariation/)

[`SharpPeriods.TateVariation.verified`](../PeriodTateVariation/Theorem.lean) concerns a geometric pair in any degree. Begin with parallel rational weight steps. [Grade.lean](../PeriodTateVariation/Grade.lean) constructs transport of their quotients before choosing a polarization. Finite monodromy on each quotient is necessary and sufficient for parallel positive integral forms there. [Pairing.lean](../PeriodTateVariation/Pairing.lean) obtains one by summing over the finite orbit of a lattice pairing on each path component. A mixed system can have infinite monodromy even when every graded quotient has finite monodromy.

[PeriodTateVariation/Flags](../PeriodTateVariation/Flags.lean) · [PeriodTateVariation/Polarization](../PeriodTateVariation/Polarization.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/hodge.md#periodtatevariation)

</details>

<a name="periodadmissibletate"></a>

<details>
<summary>Boundary monodromy for mixed Hodge–Tate data · <code>PeriodAdmissibleTate</code></summary>

[Lean source](../PeriodAdmissibleTate.lean) · [Supporting files](../PeriodAdmissibleTate/)

Take parallel rational weights and rational graded polarizations on
the relative cohomology of an algebraic pair. If the grades are of
type `(p,p)` and the weight labels are distinct even integers,
[Diagonal](../PeriodAdmissibleTate/Diagonal.lean) proves existence of the relative monodromy
filtration at every meromorphic puncture. Over both coefficient
fields it is the original weight filtration, indexed by the labels.
There is no splitting hypothesis on the extension.

[PeriodAdmissibleTate/Isometry](../PeriodAdmissibleTate/Isometry.lean) · [PeriodAdmissibleTate/Finite](../PeriodAdmissibleTate/Finite.lean) · [PeriodAdmissibleTate/Spaced](../PeriodAdmissibleTate/Spaced.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/hodge.md#periodadmissibletate)

</details>

<a name="periodkashiwaratate"></a>

<details>
<summary>Admissibility and the mixed Hodge limit for Tate variations · <code>PeriodKashiwaraTate</code></summary>

[Lean source](../PeriodKashiwaraTate.lean) · [Supporting files](../PeriodKashiwaraTate/)

[The theorem](../PeriodKashiwaraTate/Theorem.lean) concerns any accepted graded-polarizable rational variation of Hodge–Tate type on a smooth stable geometric pair. The original weights are even and all non-diagonal Hodge components of each grade vanish. On any meromorphic arc and in any unipotent chart, admissibility is equivalent to existence of the unique mixed Hodge limit with the original weight steps as mixed substructures. It is also equivalent to each original grade still having its single Hodge step at half its weight. No graded limit assumption is needed.

[PeriodKashiwaraTate/Monodromy](../PeriodKashiwaraTate/Monodromy.lean) · [PeriodKashiwaraTate/Ranks](../PeriodKashiwaraTate/Ranks.lean) · [PeriodKashiwaraTate/Opposition](../PeriodKashiwaraTate/Opposition.lean) · [PeriodKashiwaraTate/Limit](../PeriodKashiwaraTate/Limit.lean) · [curves](curves.md#periodmarkedadmissibility) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/hodge.md#periodkashiwaratate)

</details>

<a name="periodlogarithmicrows"></a>

<details>
<summary>Algebraicity and the canonical extension of logarithmic period frames · <code>PeriodLogarithmicRows</code></summary>

[Lean source](../PeriodLogarithmicRows.lean) · [Supporting files](../PeriodLogarithmicRows/)

[The checked result](../PeriodLogarithmicRows/Theorem.lean) applies to any smooth stable algebraic pair with a [Betti basis](../PeriodLogarithmicRows/Frame.lean) obeying the logarithmic transport law of regular units. It applies independently to every regular realization. The basis comes from global algebraic sections, and every subset spans an algebraic subbundle.

[PeriodLogarithmicRows/Germ](../PeriodLogarithmicRows/Germ.lean) · [PeriodLogarithmicRows/Existence](../PeriodLogarithmicRows/Existence.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/hodge.md#periodlogarithmicrows)

</details>

<a name="periodlogarithmicflags"></a>

<details>
<summary>Admissibility in a logarithmic frame · <code>PeriodLogarithmicFlags</code></summary>

[Lean source](../PeriodLogarithmicFlags.lean) · [Supporting files](../PeriodLogarithmicFlags/)

[The theorem](../PeriodLogarithmicFlags/Theorem.lean) proves the freeness of all double grades in Deligne's lattice on every meromorphic curve for two flags adapted to the same logarithmic frame in an accepted mixed system. In the Tate case with two consecutive possible Hodge indices, a rational weight system with bounded graded transport and a compatible Hodge flag suffice. The result constructs the algebraic variation and proves both boundary conditions.

[PeriodLogarithmicFlags/Generic](../PeriodLogarithmicFlags/Generic.lean) · [PeriodLogarithmicFlags/Adapted](../PeriodLogarithmicFlags/Adapted.lean) · [PeriodLogarithmicFlags/Width](../PeriodLogarithmicFlags/Width.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/hodge.md#periodlogarithmicflags)

</details>

<a name="periodlogarithmiclimit"></a>

<details>
<summary>Deligne specialization and the Betti limit · <code>PeriodLogarithmicLimit</code></summary>

[Lean source](../PeriodLogarithmicLimit.lean) · [Supporting files](../PeriodLogarithmicLimit/)

[The theorem](../PeriodLogarithmicLimit/Theorem.lean) identifies both specializations of the filtered left module of a marked affine line with the limiting mixed Hodge structure on its actual relative cohomology. It works in every realization, on every meromorphic germ in every chart. On sufficiently small discs it gives fundamental solutions. For each solution and every positive power covering it gives a unipotent chart and proves the comparison in every such chart.

[PeriodLogarithmicLimit/Ramification](../PeriodLogarithmicLimit/Ramification.lean) · [PeriodLogarithmicLimit/Generic](../PeriodLogarithmicLimit/Generic.lean) · [PeriodLogarithmicLimit/Filtrations](../PeriodLogarithmicLimit/Filtrations.lean) · [PeriodMarkedLimit/Leading](../PeriodMarkedLimit/Leading.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/hodge.md#periodlogarithmiclimit)

</details>

<a name="periodsplitsymmetry"></a>

<details>
<summary>Geometric symmetries and rational splitting · <code>PeriodSplitSymmetry</code></summary>

[Lean source](../PeriodSplitSymmetry.lean) · [Supporting files](../PeriodSplitSymmetry/)

[Theorem](../PeriodSplitSymmetry/Theorem.lean) proves that a weight step of a rational mixed Hodge structure splits when it is the kernel of a mixed endomorphism. The complementary space is its image. The canonical projection preserves the Hodge filtration by strictness. Rational lifts through the square of the endomorphism prove rationality. [Morphisms](../PeriodSplitSymmetry/Morphisms.lean) and [Subquotient](../PeriodSplitSymmetry/Subquotient.lean) give functoriality and inheritance across injections and surjections.

[PeriodSplitSymmetry/Cycle](../PeriodSplitSymmetry/Cycle.lean) · [PeriodSplitSymmetry/Geometric](../PeriodSplitSymmetry/Geometric.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/hodge.md#periodsplitsymmetry)

</details>

<a name="periodweightretractions"></a>

<details>
<summary>Rational retractions onto weight steps · <code>PeriodWeightRetractions</code></summary>

[Lean source](../PeriodWeightRetractions.lean) · [Supporting files](../PeriodWeightRetractions/)

[Theorem](../PeriodWeightRetractions/Theorem.lean) packages four ingredients for the boundary test on split mixed structures. Strictness makes a rational Hodge retraction onto a weight step unique. The set of rational matrices on a full Betti lattice is countable. On a connected, locally connected, locally compact Hausdorff space the unique retractions of a continuously generated family with locally constant ranks are constant in a fixed trivialization. [Countable](../PeriodWeightRetractions/Countable.lean) uses the Baire theorem on the complement of the interiors of the fibers.

[PeriodWeightRetractions/Dimension](../PeriodWeightRetractions/Dimension.lean) · [PeriodWeightRetractions/Relative](../PeriodWeightRetractions/Relative.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/hodge.md#periodweightretractions)

</details>

<a name="periodsaitosplit"></a>

<details>
<summary>A boundary theorem for split variations of any Hodge type · <code>PeriodSaitoSplit</code></summary>

[Lean source](../PeriodSaitoSplit.lean) · [Supporting files](../PeriodSaitoSplit/)

[Theorem](../PeriodSaitoSplit/Theorem.lean) applies to a graded-polarized mixed variation on the actual Betti lattice of any pair on a smooth stable base. Suppose each weight step admits a rational retraction preserving the Hodge filtration at each point. Both boundary tests hold, and every meromorphic disc has the unique mixed Hodge limit in every unipotent chart. There is no condition on the variation of the chosen splittings and no assumption of finite monodromy on the pure grades.

[PeriodSaitoSplit/Stalk](../PeriodSaitoSplit/Stalk.lean) · [PeriodSaitoSplit/Rigid](../PeriodSaitoSplit/Rigid.lean) · [PeriodSaitoSplit/Residue](../PeriodSaitoSplit/Residue.lean) · [PeriodSaitoSplit/Extension](../PeriodSaitoSplit/Extension.lean) · [PeriodSaitoSplit/Admissible](../PeriodSaitoSplit/Admissible.lean) · [periodweightretractions](#periodweightretractions) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/hodge.md#periodsaitosplit)

</details>

## The pure limit in one variable

Follow the estimates and rescaling argument of Sabbah and Schnell from the [norm of a nilpotent chain](#periodschmidnorm) to [opposition on the monodromy grades](#periodschmidpure). The [geometric comparison](#periodschmidgeometric) identifies the untwisted flags used in this argument on each polarized weight quotient.

<a name="periodschmidcoordinates"></a>

<details>
<summary>Monodromy frames on weight quotients · <code>PeriodSchmidCoordinates</code></summary>

[Lean source](../PeriodSchmidCoordinates.lean) · [Supporting files](../PeriodSchmidCoordinates/)

`SharpPeriods.SchmidCoordinates.verified` chooses coordinates on each actual quotient Wᵢ/Wᵢ₋₁, with lifts in Wᵢ. The shifted relative filtration becomes a coordinate flag with integer degrees summing to zero. The proof transports injectivity and surjectivity of the Lefschetz arrows to these coordinates, identifies the filtration with the canonical one for the induced nilpotent operator and pairs the basis degrees k and −k. Lifts need not form a monodromy-invariant complement.

</details>

<a name="periodschmidframes"></a>

<details>
<summary>Polarized variations in arbitrary horizontal coordinates · <code>PeriodSchmidFrames</code></summary>

[Lean source](../PeriodSchmidFrames.lean) · [Supporting files](../PeriodSchmidFrames/)

`SharpPeriods.SchmidFrames.verified` constructs the metric and proves deck equivariance in a horizontal frame chosen on a weight quotient. Lower-weight correction terms disappear from the induced projection and from both arguments of the polarization. The proof works after any positive power cover and projects nilpotent exponentials by a finite series. No flat splitting of the weight filtration is required.

</details>

<a name="periodschmidnorm"></a>

<details>
<summary>The Hodge norm of a nilpotent chain · <code>PeriodSchmidNorm</code></summary>

[Lean source](../PeriodSchmidNorm.lean) · [Supporting files](../PeriodSchmidNorm/)

[SharpPeriods.SchmidNorm.bound](../PeriodSchmidNorm.lean) applies to a polarized horizontal grading on the upper half-plane whose Hodge metric satisfies

$$H(z+1)=\exp(N)^* H(z)\exp(N).$$

If $N^{k+1}v=0$, then for each $j\ge 0$ there is $C$ such that

$$\Vert N^jv\Vert _{H(iy)}^2 \le C y^{k-2j} \qquad (y\ge 1).$$

Only the chain of $v$ has to terminate. The theorem imposes no nilpotence condition on the other vectors. The certificate `SharpPeriods.SchmidNorm.verified` includes the estimate on the entire strip $0\le x\le1,\ y\ge1$ for vectors $\exp(-xN)N^jv$, and the subharmonicity used in the proof. This is an upper bound on the squared norm. It does not by itself construct a limiting filtration.

[PeriodSchmidNorm/Metric](../PeriodSchmidNorm/Metric.lean) · [PeriodSchmidNorm/Pairing](../PeriodSchmidNorm/Pairing.lean) · [PeriodSchmidNorm/Energy](../PeriodSchmidNorm/Energy.lean) · [PeriodSchmidNorm/Calculus](../PeriodSchmidNorm/Calculus.lean) · [PeriodSchmidNorm/Transport](../PeriodSchmidNorm/Transport.lean) · [PeriodSchmidNorm/Equation](../PeriodSchmidNorm/Equation.lean) · [PeriodSchmidNorm/Chain](../PeriodSchmidNorm/Chain.lean) · [PeriodSchmidNorm/Weights](../PeriodSchmidNorm/Weights.lean) · [PeriodSchmidNorm/Square](../PeriodSchmidNorm/Square.lean) · [PeriodSchmidNorm/Sum](../PeriodSchmidNorm/Sum.lean) · [PeriodSchmidNorm/Logarithm](../PeriodSchmidNorm/Logarithm.lean) · [PeriodSchmidNorm/Cylinder](../PeriodSchmidNorm/Cylinder.lean) · [PeriodSchmidNorm/Uniform](../PeriodSchmidNorm/Uniform.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/hodge.md#periodschmidnorm)

</details>

<a name="periodschmidmatrix"></a>

<details>
<summary>Compactness of the rescaled Hodge decomposition · <code>PeriodSchmidMatrix</code></summary>

[Lean source](../PeriodSchmidMatrix.lean) · [Supporting files](../PeriodSchmidMatrix/)

`SharpPeriods.SchmidMatrix.verified` packages the growth estimate on the centered monodromy filtration, compactness of the projections, and the limit of the form.

The hypotheses in `compact` supply an equivariant Hodge grading on the upper half-plane and integer weights of sum zero.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/hodge.md#periodschmidmatrix)

</details>

<a name="periodschmidsplit"></a>

<details>
<summary>Linear algebra of the pure limit · <code>PeriodSchmidSplit</code></summary>

[Lean source](../PeriodSchmidSplit.lean) · [Supporting files](../PeriodSchmidSplit/)

`SharpPeriods.SchmidSplit.verified` concerns a finite Hodge decomposition with positive signed metric and two opposite adjoint endomorphisms A and B. They act in adjacent degrees in opposite directions, with bracket 2(A−B). A trace calculation forces their diagonal blocks to commute. Twice the Hodge grading minus the diagonal part of A then commutes with both operators.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/hodge.md#periodschmidsplit)

</details>

<a name="periodschmidorbit"></a>

<details>
<summary>Opposition on the homogeneous pieces · <code>PeriodSchmidOrbit</code></summary>

[Lean source](../PeriodSchmidOrbit.lean) · [Supporting files](../PeriodSchmidOrbit/)

`SharpPeriods.SchmidOrbit.verified` applies the trace argument of SchmidSplit to the two gradings obtained by conjugating D by exp(±Z), where [D,Z] = −2Z. It proves the conjugation identity by a finite series and constructs both embeddings on each homogeneous piece. In the polarized situation with the specified horizontal actions, opposite exponential pullbacks of the upper and lower Hodge flags are complementary at the shifted indices p and p−k.

</details>

<a name="periodschmidscale"></a>

<details>
<summary>Rescaling a filtered space · <code>PeriodSchmidScale</code></summary>

[Lean source](../PeriodSchmidScale.lean) · [Supporting files](../PeriodSchmidScale/)

`SharpPeriods.SchmidScale.verified` scales a vector of chosen integral degree k by t^k and uses the height t² on the half-plane. Only the degree −2 part of the scaled residue survives. Each lifted vector in the central flag, with an error decreasing faster than every inverse power of t, contributes its highest component to the rescaled flag. The dimension argument shows that these components give the whole flag.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/hodge.md#periodschmidscale)

</details>

<a name="periodschmidgeometric"></a>

<details>
<summary>The geometric period map after untwisting · <code>PeriodSchmidGeometric</code></summary>

[Lean source](../PeriodSchmidGeometric.lean) · [Supporting files](../PeriodSchmidGeometric/)

`SharpPeriods.SchmidGeometric.verified` compares the actual polarized quotient of a mixed geometric variation with the upper and lower Hodge flags in the rescaling argument. The proof uses the relative cohomology local system of the given pair, its integral lattice and its graded polarization. It proves constancy of Betti conjugation in horizontal coordinates, identifies the induced exponential with the deck action on the power cover and computes the offset from the radius of the disc.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/hodge.md#periodschmidgeometric)

</details>

<a name="periodschmidpure"></a>

<details>
<summary>The pure limit on a punctured disc · <code>PeriodSchmidPure</code></summary>

[Lean source](../PeriodSchmidPure.lean) · [Supporting files](../PeriodSchmidPure/)

`SharpPeriods.SchmidPure.verified` proves opposition of the limiting flags on every grade of the monodromy filtration for a polarized complex variation in flat coordinates. The inputs include a unipotent deck operator, its weight grading, and two horizontal flags of complementary dimensions which admit rapidly convergent untwisted lifts. Compactness, polarization of the rescaled limit, and opposition follow in Lean. The unipotent isometry has skew-adjoint nilpotent logarithm by the finite logarithm formula.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/hodge.md#periodschmidpure)

</details>

## From pure grades to a mixed limit

[Kashiwara’s reduction](#periodkashiwaralimit) assembles opposition on the original weight grades into opposition for the relative monodromy weights. For the converse, [symmetry of the limiting Hodge numbers](#periodkashiwararank) recovers freeness. The [disc theorem](#periodschmiddisc) combines the two directions.

<a name="periodkashiwaralimit"></a>

<details>
<summary>Opposition on the limit from the original weight grades · <code>PeriodKashiwaraLimit</code></summary>

[Lean source](../PeriodKashiwaraLimit.lean) · [Supporting files](../PeriodKashiwaraLimit/)

[The theorem](../PeriodKashiwaraLimit/Theorem.lean) concerns a nilpotent operator N, original weights W, relative monodromy weights M, and two decreasing flags. N lowers both flags by one. Opposition for M on each original weight grade is equivalent to opposition on every W step, and also to opposition on the whole space, each step and each subquotient together with strict compatibility of the three filtrations. The subquotients are represented by the inverse images of their subspaces. The original weight indices may be nonconsecutive. There is no assumption of a splitting.

[Kashiwara](https://content.ems.press/assets/public/full-texts/serials/prims/22/5/3317/online/10.2977-prims-1195177264.pdf#page=9) · [PeriodKashiwaraLimit/Strict](../PeriodKashiwaraLimit/Strict.lean) · [PeriodKashiwaraLimit/Compatibility](../PeriodKashiwaraLimit/Compatibility.lean) · [PeriodKashiwaraLimit/Opposition](../PeriodKashiwaraLimit/Opposition.lean) · [PeriodKashiwaraLimit/Quotient](../PeriodKashiwaraLimit/Quotient.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/hodge.md#periodkashiwaralimit)

</details>

<a name="periodkashiwarabetti"></a>

<details>
<summary>The rational mixed limit and strict morphisms · <code>PeriodKashiwaraBetti</code></summary>

[Lean source](../PeriodKashiwaraBetti.lean) · [Supporting files](../PeriodKashiwaraBetti/)

[The theorem](../PeriodKashiwaraBetti/Theorem.lean) uses the rational derived stalk and the integral lattice of a stable relative pair. Given original rational parallel weights and a bounded transverse candidate for the limiting Hodge flag, it proves the following equivalence. There is a unique mixed Hodge structure with that flag, relative monodromy weights, and all original weight subspaces as mixed substructures if and only if relative monodromy exists and the original grades are opposed for their monodromy weights.

[PeriodKashiwaraBetti/Reality](../PeriodKashiwaraBetti/Reality.lean) · [PeriodKashiwaraBetti/Logarithm](../PeriodKashiwaraBetti/Logarithm.lean) · [PeriodKashiwaraBetti/Maps](../PeriodKashiwaraBetti/Maps.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/hodge.md#periodkashiwarabetti)

</details>

<a name="periodkashiwaradisc"></a>

<details>
<summary>The mixed limit on an arbitrary meromorphic boundary disc · <code>PeriodKashiwaraDisc</code></summary>

[Lean source](../PeriodKashiwaraDisc.lean) · [Supporting files](../PeriodKashiwaraDisc/)

[The theorem](../PeriodKashiwaraDisc/Theorem.lean) takes an accepted graded-polarizable rational variation on the relative cohomology of a smooth stable stratum. It takes the Hodge flag at the origin of any unipotent Deligne extension and carries it to the Betti fiber by the perverse comparison. [Horizontal](../PeriodKashiwaraDisc/Horizontal.lean) derives the boundedness and transversality of that flag by the logarithmic residue formula.

[PeriodKashiwaraDisc/Criterion](../PeriodKashiwaraDisc/Criterion.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/hodge.md#periodkashiwaradisc)

</details>

<a name="periodkashiwaranumbers"></a>

<details>
<summary>Symmetry of the limiting Hodge numbers · <code>PeriodKashiwaraNumbers</code></summary>

[Lean source](../PeriodKashiwaraNumbers.lean) · [Supporting files](../PeriodKashiwaraNumbers/)

[The theorem](../PeriodKashiwaraNumbers/Theorem.lean) assumes opposition on the monodromy grades of each original weight and the relative Lefschetz isomorphisms. It proves numerical symmetry on each original weight c. With a real structure the dimensions of the filtered subspaces at p and c + 1 − p add up to the dimension of that weight grade.

[PeriodKashiwaraNumbers/Lefschetz](../PeriodKashiwaraNumbers/Lefschetz.lean) · [PeriodKashiwaraNumbers/Symmetry](../PeriodKashiwaraNumbers/Symmetry.lean) · [PeriodKashiwaraNumbers/Conjugate](../PeriodKashiwaraNumbers/Conjugate.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/hodge.md#periodkashiwaranumbers)

</details>

<a name="periodkashiwararank"></a>

<details>
<summary>The mixed limit implies boundary admissibility · <code>PeriodKashiwaraRank</code></summary>

[Lean source](../PeriodKashiwaraRank.lean) · [Supporting files](../PeriodKashiwaraRank/)

[The theorem](../PeriodKashiwaraRank/Theorem.lean) is local on any meromorphic disc in any smooth geometric stratum with an accepted variation. It identifies freeness of all double grades with symmetry of the limiting Hodge numbers on the original weight grades. Existence of a mixed Hodge limit with the relative monodromy weights and all original weight steps as mixed substructures **implies both** boundary conditions. Equivalently, the second boundary condition together with graded opposition implies the first, and there is a unique such limit.

[PeriodKashiwaraRank/Nearby](../PeriodKashiwaraRank/Nearby.lean) · [PeriodKashiwaraRank/Formal](../PeriodKashiwaraRank/Formal.lean) · [PeriodKashiwaraRank/Rigidity](../PeriodKashiwaraRank/Rigidity.lean) · [PeriodKashiwaraRank/Limit](../PeriodKashiwaraRank/Limit.lean) · [periodkashiwaralimit](#periodkashiwaralimit) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/hodge.md#periodkashiwararank)

</details>

<a name="periodschmiddisc"></a>

<details>
<summary>Saito's two tests and the actual limiting mixed Hodge structure · <code>PeriodSchmidDisc</code></summary>

[Lean source](../PeriodSchmidDisc.lean) · [Supporting files](../PeriodSchmidDisc/)

`SharpPeriods.SchmidDisc.verified` proves a criterion on any smooth geometric stratum carrying an accepted rational graded-polarizable system. On a meromorphic disc fix a unipotent power cover and the Betti identification. The two boundary conditions hold exactly when the rational nearby cohomology admits a mixed Hodge structure with the following properties, which determine it uniquely. Its Hodge filtration is the specialization in the unipotent Deligne extension, its weight filtration is relative monodromy and every original weight step is a substructure. Existence in one chart with the common integral cover exponent suffices. The conclusion holds in every chart after every unipotent power cover.

[Saito (guide)](https://arxiv.org/pdf/1605.00435#page=13) · [Kashiwara](https://content.ems.press/assets/public/full-texts/serials/prims/22/5/3317/online/10.2977-prims-1195177264.pdf#page=9) · [Sabbah and Schnell](https://www.math.stonybrook.edu/~cschnell/pdf/papers/VHS-disk.pdf) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/hodge.md#periodschmiddisc)

</details>

## Primitive polarization and bounds for monodromy

Identify the [primitive subquotients](#periodkashiwaraprimitive) and follow the [polarization](#periodprimitivedisc) from an original weight grade to its primitive parts. Once both disc tests hold, the range of Hodge indices gives a [nilpotence bound on the whole stalk](#periodprimitivestructure).

<a name="periodkashiwaraprimitive"></a>

<details>
<summary>Primitive decomposition on a relative monodromy grade · <code>PeriodKashiwaraPrimitive</code></summary>

[Lean source](../PeriodKashiwaraPrimitive.lean) · [Supporting files](../PeriodKashiwaraPrimitive/)

`KashiwaraPrimitive.verified` works on the interval $B/A$ of original weights in a limiting mixed Hodge structure. The layer of degree $m$ is $B\cap M_m$ modulo its intersection with $A+M_{m-1}$. If the relative Lefschetz isomorphisms are centered at $c$, the primitive part in degree $c+j$ is the kernel of $N^{j+1}$ to degree $c-j-2$ on this interval.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/hodge.md#periodkashiwaraprimitive)

</details>

<a name="periodschmidprimitive"></a>

<details>
<summary>Primitive polarization of a limiting period map · <code>PeriodSchmidPrimitive</code></summary>

[Lean source](../PeriodSchmidPrimitive.lean) · [Supporting files](../PeriodSchmidPrimitive/)

`SchmidPrimitive.verified` strengthens the opposition theorem of `SchmidPure`. On the primitive part of each monodromy grade the form obtained by inserting $(iN)^k$ in the second argument of the initial Hermitian form is well defined. Distinct Hodge types are orthogonal. On each type of index $p$ its product with $(-1)^p$ is strictly positive away from the preceding weight step. The conventions here use the normalized Hodge indices and the period map generator for which the deck transformation is $\exp N$.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/hodge.md#periodschmidprimitive)

</details>

<a name="periodprimitivebetti"></a>

<details>
<summary>Primitive parts on the rational geometric stalk · <code>PeriodPrimitiveBetti</code></summary>

[Lean source](../PeriodPrimitiveBetti.lean) · [Supporting files](../PeriodPrimitiveBetti/)

`PrimitiveBetti.verified` applies the relative Lefschetz decomposition to the cohomology of an arbitrary pair with supplied graded-polarizable flags and a limiting structure. Both the primitive numerator and its denominator are scalar extensions of the subspaces computed on the rational stalk by the normalized logarithm and the two weights.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/hodge.md#periodprimitivebetti)

</details>

<a name="periodprimitivehermitian"></a>

<details>
<summary>A polarized structure from a sesquilinear pairing · <code>PeriodPrimitiveHermitian</code></summary>

[Lean source](../PeriodPrimitiveHermitian.lean) · [Supporting files](../PeriodPrimitiveHermitian/)

The target `PrimitiveHermitian.verified` constructs the unique `HodgeStructure` with the given conjugation, types and form. Inputs are an involution fixing a spanning rational set, a finite spanning family of conjugate types, orthogonality, signed positivity and rational values after removal of the Weil phase.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/hodge.md#periodprimitivehermitian)

</details>

<a name="periodprimitivequotient"></a>

<details>
<summary>Hodge structures on primitive rational subquotients · <code>PeriodPrimitiveQuotient</code></summary>

[Lean source](../PeriodPrimitiveQuotient.lean) · [Supporting files](../PeriodPrimitiveQuotient/)

`PrimitiveQuotient.verified` descends the specified primitive form to the quotient by the lower weights. It identifies the quotient conjugation, the full integral lattice obtained by restriction and projection and every Hodge step. The resulting `HodgeStructure` is unique with those types and values of the form. Its bilinear polarization has rational values and a common finite denominator on the induced integral lattice.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/hodge.md#periodprimitivequotient)

</details>

<a name="periodprimitivedisc"></a>

<details>
<summary>Polarized limits on the original relative cohomology · <code>PeriodPrimitiveDisc</code></summary>

[Lean source](../PeriodPrimitiveDisc.lean) · [Supporting files](../PeriodPrimitiveDisc/)

For an accepted system on a smooth geometric stratum, `PrimitiveDisc.verified` identifies the two disc conditions with a unique limit satisfying `SaitoInvariant.Full` and the primitive polarization theorem on **every** original weight and monodromy grade. The input polarization is that of the original system. There is no extra limit or primitive polarization hypothesis.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/hodge.md#periodprimitivedisc)

</details>

<a name="periodprimitivestructure"></a>

<details>
<summary>Primitive Hodge structures and monodromy bounds · <code>PeriodPrimitiveStructure</code></summary>

[Lean source](../PeriodPrimitiveStructure.lean) · [Supporting files](../PeriodPrimitiveStructure/)

For an accepted variation on the relative cohomology of a pair, `verified` characterizes both boundary tests by a unique limit on each disc. `Full` includes the strict comparison on the original disc and the polarized primitive decomposition from [PrimitiveDisc](#periodprimitivedisc).

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/hodge.md#periodprimitivestructure)

</details>

## Weights on nearby and vanishing cycles

Compare the [gluing data on a unipotent cover](#periodsaitonearby) with the [filtered extensions on the original disc](#periodsaitocurve). On that disc only the generalized eigenspace for eigenvalue one contributes to the [exceptional gluing](#periodsaitoinvariant).

<a name="periodkashiwaraglue"></a>

<details>
<summary>Canonical vanishing-cycle weights · <code>PeriodKashiwaraGlue</code></summary>

[Lean source](../PeriodKashiwaraGlue.lean) · [Supporting files](../PeriodKashiwaraGlue/)

For two arrows f and g with composite N on the nearby space, `SharpPeriods.KashiwaraGlue.verified` constructs the unique weights on the vanishing space that have strict support on every grade and the prescribed relative filtration P.

[Kashiwara](https://content.ems.press/assets/public/full-texts/serials/prims/22/5/3317/online/10.2977-prims-1195177264.pdf#page=14) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/hodge.md#periodkashiwaraglue)

</details>

<a name="periodkashiwaraweights"></a>

<details>
<summary>Weight and Hodge filtrations at a puncture · <code>PeriodKashiwaraWeights</code></summary>

[Lean source](../PeriodKashiwaraWeights.lean) · [Supporting files](../PeriodKashiwaraWeights/)

`KashiwaraWeights.verified` connects a weight flag in finitely many strictly increasing integral weights to its integer indexing, including gaps. It gives the canonical filtration of `KashiwaraGlue` for a mixed Hodge structure on nearby cycles and one on vanishing cycles when the canonical map has type (0,0) and variation has type (−1,−1).

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/hodge.md#periodkashiwaraweights)

</details>

<a name="periodsaitonearby"></a>

<details>
<summary>Canonical extension weights on a unipotent cover · <code>PeriodSaitoNearby</code></summary>

[Lean source](../PeriodSaitoNearby.lean) · [Supporting files](../PeriodSaitoNearby/)

For a supplied accepted variation, `SaitoNearby.verified` relates both disc tests to the unique mixed limit with gluing data. On the unipotent cover `KashiwaraGlue` gives the weights for extension by zero, open direct image and intermediate extension. On the original disc only eigenvalue one contributes to exceptional gluing.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/hodge.md#periodsaitonearby)

</details>

<a name="periodsaitodifferential"></a>

<details>
<summary>Differential submodules of a meromorphic connection · <code>PeriodSaitoDifferential</code></summary>

[Lean source](../PeriodSaitoDifferential.lean) · [Supporting files](../PeriodSaitoDifferential/)

Fix a rationally specializable connection on the germ of a smooth curve and a horizontal subspace $W$ of the localized system. $U$ is a module over holomorphic germs inside the localization. The target `SaitoDifferential.verified` classifies all $U$ closed under ordinary differentiation with localization $W$.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/hodge.md#periodsaitodifferential)

</details>

<a name="periodsaitovanishing"></a>

<details>
<summary>Weight filtration of a meromorphic differential module · <code>PeriodSaitoVanishing</code></summary>

[Lean source](../PeriodSaitoVanishing.lean) · [Supporting files](../PeriodSaitoVanishing/)

The target `SaitoVanishing.verified` uses a rationally specializable connection, bounded horizontal weights and a relative monodromy filtration on the unipotent nearby grade. It constructs bounded increasing weights in the actual localization and on its intermediate extension.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/hodge.md#periodsaitovanishing)

</details>

<a name="periodsaitocurve"></a>

<details>
<summary>Admissibility and canonical extension weights on the original disc · <code>PeriodSaitoCurve</code></summary>

[Lean source](../PeriodSaitoCurve.lean) · [Supporting files](../PeriodSaitoCurve/)

`SaitoCurve.verified` applies to any accepted graded-polarizable mixed system for a regular realization of a geometric pair on a smooth stratum.

`star` and `middle` are explicit filtrations of differential modules on the **original** curve germ.

[Saito (guide)](https://arxiv.org/pdf/1605.00435#page=13) · [Saito (guide)](https://arxiv.org/pdf/1605.00435) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/hodge.md#periodsaitocurve)

</details>

<a name="periodsaitoinvariant"></a>

<details>
<summary>Rational comparison of filtered extensions on the original disc · <code>PeriodSaitoInvariant</code></summary>

[Lean source](../PeriodSaitoInvariant.lean) · [Supporting files](../PeriodSaitoInvariant/)

The closed target `SaitoInvariant.verified` identifies the exceptional grade of `SaitoCurve` with rational gluing data for the actual loop of the pair, for arbitrary quasi-unipotent monodromy.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/hodge.md#periodsaitoinvariant)

</details>

## Substructures and exactness of limits

First use [filtration degrees](#periodfiltrationdegree) to detect mixed substructures. The [monodromy degree inequality](#periodmonodromydegree) explains when the relative filtration restricts to a subspace. For a compatible rational map between two limits, [strictness](#periodsaitoexact) holds on intersections of the original weights, monodromy weights and Hodge steps.

<a name="periodfiltrationdegree"></a>

<details>
<summary>Detecting mixed Hodge substructures by degrees · <code>PeriodFiltrationDegree</code></summary>

[Lean source](../PeriodFiltrationDegree.lean) · [Supporting files](../PeriodFiltrationDegree/)

The degree of an increasing filtration on a subspace is the sum of its indices times the dimensions of its grades. For a decreasing filtration the increasing flag here uses the negative of the Hodge index.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/hodge.md#periodfiltrationdegree)

</details>

<a name="periodmonodromydegree"></a>

<details>
<summary>Restricting the relative monodromy filtration · <code>PeriodMonodromyDegree</code></summary>

[Lean source](../PeriodMonodromyDegree.lean) · [Supporting files](../PeriodMonodromyDegree/)

Let $N$ be a nilpotent operator, $W$ the original weights and $M$ a relative monodromy filtration. For an $N$-stable subspace $A$, `verified.degree` proves that the degree of $M$ on $A$ is at most that of $W$. Positive monodromy grades inject into opposite grades when $W$ is imposed after intersecting with the monodromy grade. The proof compares this order of operations with imposing $W$ before taking the grade.

[periodfiltrationdegree](#periodfiltrationdegree) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/hodge.md#periodmonodromydegree)

</details>

<a name="periodsaitoexact"></a>

<details>
<summary>Exactness of the mixed limit · <code>PeriodSaitoExact</code></summary>

[Lean source](../PeriodSaitoExact.lean) · [Supporting files](../PeriodSaitoExact/)

`Data` consists of a lattice, a nilpotent candidate, original weights and a specialized Hodge flag. The total Hodge degree agrees with the original weight degree. `Limit` asks for the mixed Hodge structure with that Hodge flag and the relative monodromy weights, in which every original weight step is a substructure.

[periodmonodromydegree](#periodmonodromydegree) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/hodge.md#periodsaitoexact)

</details>

<a name="periodsaitodegree"></a>

<details>
<summary>The Hodge degree before imposing admissibility · <code>PeriodSaitoDegree</code></summary>

[Lean source](../PeriodSaitoDegree.lean) · [Supporting files](../PeriodSaitoDegree/)

`data` reads the original integral-indexed weights, the normalized Betti logarithm and the limiting Hodge flag in an actual unipotent Deligne chart. The variation on the smooth stratum must be accepted.

[periodsaitoexact](#periodsaitoexact) · [periodschmiddisc](#periodschmiddisc) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/hodge.md#periodsaitodegree)

</details>

<a name="periodsaitosubvariation"></a>

<details>
<summary>Admissibility of subvariations and quotients · <code>PeriodSaitoSubvariation</code></summary>

[Lean source](../PeriodSaitoSubvariation.lean) · [Supporting files](../PeriodSaitoSubvariation/)

`verified` applies to two geometric relative cohomology systems on the same smooth stratum. Supply accepted graded-polarized variations on each and a flat rational morphism respecting the increasing original weights and decreasing Hodge filtrations on the stratum. The finite presentations of the weight flags, the cohomological degrees and the regular perverse realizations may all differ. The morphism may be specified on cohomology or contravariantly on cycles.

[periodsaitoexact](#periodsaitoexact) · [periodsaitodegree](#periodsaitodegree) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/hodge.md#periodsaitosubvariation)

</details>

<a name="periodsaitocollections"></a>

<details>
<summary>Limits of mixed Hodge structures under several comparisons · <code>PeriodSaitoCollections</code></summary>

[Lean source](../PeriodSaitoCollections.lean) · [Supporting files](../PeriodSaitoCollections/)

`SharpPeriods.SaitoCollections.verified` takes a finite family of limiting mixed structures and a candidate with the ordinary Hodge number balance. The normalized logarithm must commute with the comparison maps. Each map is rational and preserves the original W and limiting F. Either jointly separating maps to the family or jointly generating maps from it suffice.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/hodge.md#periodsaitocollections)

</details>

## Detecting admissibility on ordinary fibers

For an existing variation, [pointwise rational comparisons](#periodsaitodetection) can transfer admissibility even if the maps vary from point to point. The [joint test](#periodsaitojoint) needs comparisons only on a dense open. The [Lean examples](#periodsaitoresults) show how to extract curve and boundary statements.

<a name="periodhodgeincidence"></a>

<details>
<summary>Rational Hodge morphisms over a one-dimensional domain · <code>PeriodHodgeIncidence</code></summary>

[Lean source](../PeriodHodgeIncidence.lean) · [Supporting files](../PeriodHodgeIncidence/)

[Theorem](../PeriodHodgeIncidence/Theorem.lean) applies to subspaces of two fixed complex vector spaces, generated by holomorphic sections of constant rank over a connected domain in the complex plane. For a fixed linear map, respecting the subspaces at an uncountable set of points implies respecting them everywhere. The proof exhibits a holomorphic minor at any point of failure.

[PeriodHodgeIncidence/Avoid](../PeriodHodgeIncidence/Avoid.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/hodge.md#periodhodgeincidence)

</details>

<a name="periodmonodromyhom"></a>

<details>
<summary>Rigidity of mixed morphisms under unipotent monodromy · <code>PeriodMonodromyHom</code></summary>

[Lean source](../PeriodMonodromyHom.lean) · [Supporting files](../PeriodMonodromyHom/)

[Theorem](../PeriodMonodromyHom/Theorem.lean) treats a class of rational mixed Hodge morphisms closed under the difference of simultaneous conjugation and identity. Suppose both operators are unipotent. On each weight grade an invariant Hodge subspace must admit an invariant complement. [Polarized](../PeriodMonodromyHom/Polarized.lean) constructs it by orthogonality whenever the operator preserves the polarization and the subspace respects the Hodge decomposition.

[PeriodMonodromyHom/Unipotent](../PeriodMonodromyHom/Unipotent.lean) · [PeriodMonodromyHom/Trace](../PeriodMonodromyHom/Trace.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/hodge.md#periodmonodromyhom)

</details>

<a name="periodsaitodetection"></a>

<details>
<summary>Comparing fibers to detect admissibility · <code>PeriodSaitoDetection</code></summary>

[Lean source](../PeriodSaitoDetection.lean) · [Supporting files](../PeriodSaitoDetection/)

`SharpPeriods.SaitoDetection.verified` considers two accepted graded-polarized variations on regular realizations of two stable pairs over the same smooth base. The ranks, weights, cohomological degrees and shifts can differ. If each ordinary mixed fiber of the first admits a rational injection into the second and the second passes both boundary tests, the first passes both tests. The dual statement holds for rational surjections. The comparison preserves the integer-indexed W and F. It can be chosen separately at every point.

[periodsaitoexact](#periodsaitoexact) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/hodge.md#periodsaitodetection)

</details>

<a name="periodsaitojoint"></a>

<details>
<summary>From joint fiberwise tests to admissibility on the whole stratum · <code>PeriodSaitoJoint</code></summary>

[Lean source](../PeriodSaitoJoint.lean) · [Supporting files](../PeriodSaitoJoint/)

On a smooth base take finitely many accepted admissible systems of stable pairs and an accepted candidate. At each point of a Zariski dense open require rational mixed maps from the candidate with zero common kernel, or maps to it with jointly spanning images. `SaitoJoint.verified` gives both disc conditions on the entire base.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/hodge.md#periodsaitojoint)

</details>

<a name="periodsaitoresults"></a>

<details>
<summary>Mixed comparison and boundary results · <code>PeriodSaitoResults</code></summary>

[Lean source](../PeriodSaitoResults.lean) · [Supporting files](../PeriodSaitoResults/)

[The assembly](../PeriodSaitoResults.lean) states the closed proposition for
each group below. The [formalization guide](../../../../docs/SharpPeriods.md)
describes the scope and the remaining general comparison problem.

[PeriodSaitoResults/MixedStructures](../PeriodSaitoResults/MixedStructures.lean) · [PeriodSaitoResults/ComparisonMaps](../PeriodSaitoResults/ComparisonMaps.lean) · [PeriodSaitoResults/CurveGeometry](../PeriodSaitoResults/CurveGeometry.lean) · [PeriodSaitoResults/ProjectiveGeometry](../PeriodSaitoResults/ProjectiveGeometry.lean) · [PeriodSaitoResults/PureHodge](../PeriodSaitoResults/PureHodge.lean) · [PeriodSaitoResults/OpenCurves](../PeriodSaitoResults/OpenCurves.lean) · [PeriodSaitoResults/MarkedGeometry](../PeriodSaitoResults/MarkedGeometry.lean) · [PeriodSaitoResults/CurveVariations](../PeriodSaitoResults/CurveVariations.lean) · [PeriodSaitoResults/DiscTests](../PeriodSaitoResults/DiscTests.lean) · [PeriodSaitoResults/Limits](../PeriodSaitoResults/Limits.lean) · [PeriodSaitoResults/AlgebraicBoundary](../PeriodSaitoResults/AlgebraicBoundary.lean) · [PeriodSaitoResults/MixedComparison](../PeriodSaitoResults/MixedComparison.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/hodge.md#periodsaitoresults)

</details>

<a name="periodsaitoresults-extracting-the-curve-theorems-in-lean"></a>

<details>
<summary>Extracting the curve theorems in Lean · <code>PeriodSaitoResults</code></summary>

[Lean source](../PeriodSaitoResults.lean) · [Supporting files](../PeriodSaitoResults/)

In the linked Lean examples, `Small X` requires Krull dimension at most one. `CompactSpace X.left` refers to the Zariski topology. The complex points may be noncompact.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/hodge.md#periodsaitoresults-extracting-the-curve-theorems-in-lean)

</details>

<a name="periodsaitoresults-extracting-two-criteria-in-lean"></a>

<details>
<summary>Extracting two criteria in Lean · <code>PeriodSaitoResults</code></summary>

[Lean source](../PeriodSaitoResults.lean) · [Supporting files](../PeriodSaitoResults/)

The linked examples extract two equivalences. Existence and uniqueness of a degree-one structure compatible with all curve maps is equivalent to `CurvePullbacks.defect A = 0`. For an accepted mixed system, both disc conditions hold precisely when `SaitoCurve.ImageTest` holds.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/hodge.md#periodsaitoresults-extracting-two-criteria-in-lean)

</details>
