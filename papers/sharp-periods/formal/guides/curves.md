# Curve periods, polarizations and moving points

[Guides by topic](../README.md#guides-by-topic) · [Module index](modules.md) · [Proof of Theorem 1.1](../../../../docs/SharpPeriods.md)

On a [smooth integral projective curve](#periodpureintrinsic), degree-one periods carry a pure Hodge structure polarized by the cup product. [Removing points and marking others](#periodpurepunctured) introduces two possible contributions. Loops around punctures detect weight two. Differences of endpoint values give weight zero.

For a family, check whether the punctures move, whether the marks move and whether the compact curve itself varies. The admissibility theorems cover different combinations of these hypotheses. For applications to higher-dimensional pairs, the [criterion using pullbacks to curves](#periodcurvepullbacks) separates detection of classes from existence of a compatible mixed structure.

## Topics

Expand a module for selected results, hypotheses and source links. **Full note** links to the unabridged discussion. The Lean source specifies the complete hypotheses.

- [The ordinary form filtration](#the-ordinary-form-filtration)
- [Projective space and its affine charts](#projective-space-and-its-affine-charts)
- [Local primitives and holomorphic periods](#local-primitives-and-holomorphic-periods)
- [The sign of the cup product](#the-sign-of-the-cup-product)
- [Purity for smooth projective curves](#purity-for-smooth-projective-curves)
- [Explicit equations and examples](#explicit-equations-and-examples)
- [Punctures, winding and residues](#punctures-winding-and-residues)
- [The two filtrations on a marked open curve](#the-two-filtrations-on-a-marked-open-curve)
- [Duality with the marked compactification](#duality-with-the-marked-compactification)
- [Labeled marks and poles on a line](#labeled-marks-and-poles-on-a-line)
- [Moving marks on projective curves](#moving-marks-on-projective-curves)
- [Moving punctures and the dual variation](#moving-punctures-and-the-dual-variation)
- [Graph complements and relative marks](#graph-complements-and-relative-marks)
- [Testing higher-dimensional pairs on curves](#testing-higher-dimensional-pairs-on-curves)
- [Testing differential equations on curves](#testing-differential-equations-on-curves)

## The ordinary form filtration

Follow [form degree](#periodpureforms) from a diagram of affine charts to the [filtration on the Betti group of a fiber](#periodpurefibers). With finite-dimensional first-page terms, a [comparison of dimensions in every degree](#periodpurerank) tests strictness of the total differential.

<a name="periodpureforms"></a>

<details>
<summary>The form-degree filtration · <code>PeriodPureForms</code></summary>

[Lean source](../PeriodPureForms.lean) · [Supporting files](../PeriodPureForms/)

[`PureForms.verified`](../PeriodPureForms.lean) constructs the decreasing
filtration by differential form degree for the ordinary relative algebraic
de Rham complex of a finite weighted diagram. This includes the
[affine Čech diagram](../PeriodAlgebraicBundleCech/Class.lean) of a scheme
pair. A cochain in step $p$ has no components of form degree below $p$.
The degree of the chart intersection or diagram vertex is counted in
the total degree $k$.

[PeriodPureForms/Filtration](../PeriodPureForms/Filtration.lean) · [PeriodPureForms/Connection](../PeriodPureForms/Connection.lean) · [PeriodPureForms/Integration](../PeriodPureForms/Integration.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpureforms)

</details>

<a name="periodpuregraded"></a>

<details>
<summary>Graded cohomology of filtered complexes · <code>PeriodPureGraded</code></summary>

[Lean source](../PeriodPureGraded.lean) · [Supporting files](../PeriodPureGraded/)

The entry point is [`SharpPeriods.PureGraded.verified`](../PeriodPureGraded.lean).
The complex may be infinite dimensional. Strictness means that each homogeneous
boundary lying in a given filtration step has a primitive in that same step.

[PeriodPureGraded/Cycles](../PeriodPureGraded/Cycles.lean) · [PeriodPureGraded/Boundaries](../PeriodPureGraded/Boundaries.lean) · [PeriodPureGraded/Edge](../PeriodPureGraded/Edge.lean) · [PeriodPureGraded/Row](../PeriodPureGraded/Row.lean) · [PeriodPureGraded/Comparison](../PeriodPureGraded/Comparison.lean) · [PeriodPureGraded/Dimensions](../PeriodPureGraded/Dimensions.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpuregraded)

</details>

<a name="periodpurecech"></a>

<details>
<summary>The intrinsic filtration on scheme periods · <code>PeriodPureCech</code></summary>

[Lean source](../PeriodPureCech.lean) · [Supporting files](../PeriodPureCech/)

The declaration `SharpPeriods.PureCech.verified` in [PeriodPureCech.lean](../PeriodPureCech.lean) ties the ordinary relative Kähler filtration to the actual completed Čech classes and the scheme period pairing.

[PeriodAlgebraicBundleOrdinary](../PeriodAlgebraicBundleOrdinary.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpurecech)

</details>

<a name="periodpuresubcover"></a>

<details>
<summary>Change of Čech cover for the form filtration · <code>PeriodPureSubcover</code></summary>

[Lean source](../PeriodPureSubcover.lean) · [Supporting files](../PeriodPureSubcover/)

The declaration `SharpPeriods.PureSubcover.verified` in [PeriodPureSubcover.lean](../PeriodPureSubcover.lean) assembles the results.

For the completed Čech model of an algebraic pair, `flag A k p` is the image of degree-`k` cocycles whose terms of form degree less than `p` vanish.

[PeriodPureSubcover/Schemes](../PeriodPureSubcover/Schemes.lean) · [PeriodAffineDescent/Augment](../PeriodAffineDescent/Augment.lean) · [PeriodSubcover/Corners](../PeriodSubcover/Corners.lean) · [PeriodLeray/Rows](../PeriodLeray/Rows.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpuresubcover)

</details>

<a name="periodpureactions"></a>

<details>
<summary>Functoriality of the intrinsic Betti filtration · <code>PeriodPureActions</code></summary>

[Lean source](../PeriodPureActions.lean) · [Supporting files](../PeriodPureActions/)

[`SharpPeriods.PureActions.verified`](../PeriodPureActions.lean) treats
arbitrary regular maps of smooth separated quasi-compact complex pairs
with closed marked parts. Pullback on actual singular cohomology preserves
the integral lattice and every canonical Hodge step. It is strict in a degree
when the two filtrations are opposed in that degree. The identity and
composition laws hold on the actual singular spaces.

[PeriodPureActions/Cycles](../PeriodPureActions/Cycles.lean) · [PeriodPureActions/Integration](../PeriodPureActions/Integration.lean) · [PeriodPureActions/Regular](../PeriodPureActions/Regular.lean) · [PeriodPureActions/Functorial](../PeriodPureActions/Functorial.lean) · [PeriodPureActions/Glue](../PeriodPureActions/Glue.lean) · [PeriodPureActions/Charts](../PeriodPureActions/Charts.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpureactions)

</details>

<a name="periodpurefibers"></a>

<details>
<summary>Ordinary de Rham filtration of individual smooth fibers · <code>PeriodPureFibers</code></summary>

[Lean source](../PeriodPureFibers.lean) · [Supporting files](../PeriodPureFibers/)

The entry point is `SharpPeriods.PureFibers.verified` in [PeriodPureFibers.lean](../PeriodPureFibers.lean).

For a closed pair over a complex base, `flag p b x k` is defined by pulling the schemes back to the single complex point `x`, taking the ordinary Kähler filtration and integrating into the dual of the actual relative singular homology at `x`. The hypotheses allow smoothness to be imposed only on the given fiber of each member of the pair. The ambient fiber must be separated and quasi-compact. No input filtration, decomposition or complex comparison matrix is required.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpurefibers)

</details>

<a name="periodpuretransfer"></a>

<details>
<summary>Real structures on the geometric fiber · <code>PeriodPureTransfer</code></summary>

[Lean source](../PeriodPureTransfer.lean) · [Supporting files](../PeriodPureTransfer/)

[`SharpPeriods.PureTransfer.verified`](../PeriodPureTransfer.lean)
proves that the comparison from the smooth fiber over the complex point
to the actual singular cohomology of the family at that point identifies
the integral lattices in both directions.

[PeriodPureTransfer/Polarization](../PeriodPureTransfer/Polarization.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpuretransfer)

</details>

<a name="periodpuredegeneration"></a>

<details>
<summary>Strictness and purity for the ordinary form filtration · <code>PeriodPureDegeneration</code></summary>

[Lean source](../PeriodPureDegeneration.lean) · [Supporting files](../PeriodPureDegeneration/)

[`PureDegeneration.verified`](../PeriodPureDegeneration.lean)
gives a criterion for strictness of the differential in
[`PureForms.filtration`](#periodpureforms).
It also treats the case with diagonal Hodge numbers.

[Lifting](../PeriodPureDegeneration/Lifting.lean) proves strictness if and only if every
homogeneous cocycle modulo the next filtration step has a
homogeneous closed lift with the same leading component.

[PeriodPureDegeneration/Rows](../PeriodPureDegeneration/Rows.lean) · [PeriodPureDegeneration/Polarization](../PeriodPureDegeneration/Polarization.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpuredegeneration)

</details>

<a name="periodpurerank"></a>

<details>
<summary>Betti numbers and the first page of the Hodge spectral sequence · <code>PeriodPureRank</code></summary>

[Lean source](../PeriodPureRank.lean) · [Supporting files](../PeriodPureRank/)

`SharpPeriods.PureRank.verified` proves the inequality between the Betti number in each degree and the sum of the horizontal form cohomology dimensions in that degree. Simultaneous equality is equivalent to strictness of the total differential for the intrinsic Hodge filtration. The hypotheses require the horizontal cohomology groups to be finite dimensional. The comparison with scheme Betti numbers uses the established perfect integration for a smooth pair.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpurerank)

</details>

<a name="periodpurediamond"></a>

<details>
<summary>Degeneration and opposition from coherent cohomology · <code>PeriodPureDiamond</code></summary>

[Lean source](../PeriodPureDiamond.lean) · [Supporting files](../PeriodPureDiamond/)

`SharpPeriods.PureDiamond.verified` applies to a smooth pair with compact ambient complex points. Assume horizontal form cohomology vanishes off the diagonal except in total degree one. In degree one assume finiteness and that the function cohomology dimension is at most the holomorphic form cohomology dimension. The total differential is strict, the resulting Betti filtrations are opposed to their integral conjugates in every degree, and there are integral polarizations in all degrees other than one. For an absolute smooth curve, the usual four coherent cohomology dimensions 1, g, g, 1 imply the full Hodge theorem of `PurePolar` including its degree-one cup form.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpurediamond)

</details>

## Projective space and its affine charts

For the [projective line](#periodpureproj), two affine charts suffice. In higher dimension, the [Čech calculation for differential forms](#periodpurebott) uses the exterior Euler sequences. It gives [Betti number one in each even degree](#periodpureprojective) from zero to twice the dimension.

<a name="periodpurecoordinates"></a>

<details>
<summary>Absolute Čech rows in affine coordinates · <code>PeriodPureCoordinates</code></summary>

[Lean source](../PeriodPureCoordinates.lean) · [Supporting files](../PeriodPureCoordinates/)

`SharpPeriods.PureCoordinates.verified` connects computations on a finite diagram of complex vector spaces to the ordinary Kähler rows of an algebraic pair whose marked part is empty.

[PeriodPureCoordinates/Indices](../PeriodPureCoordinates/Indices.lean) · [PeriodPureCoordinates/Differential](../PeriodPureCoordinates/Differential.lean) · [PeriodPureCoordinates/Model](../PeriodPureCoordinates/Model.lean) · [PeriodPureCoordinates/Vanishing](../PeriodPureCoordinates/Vanishing.lean) · [PeriodPureCoordinates/Line](../PeriodPureCoordinates/Line.lean) · [PeriodPureCoordinates/Presentation](../PeriodPureCoordinates/Presentation.lean) · [PeriodPureCoordinates/Atlas](../PeriodPureCoordinates/Atlas.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpurecoordinates)

</details>

<a name="periodpureatlas"></a>

<details>
<summary>Recovering the Čech rings from an affine scheme presentation · <code>PeriodPureAtlas</code></summary>

[Lean source](../PeriodPureAtlas.lean) · [Supporting files](../PeriodPureAtlas/)

The entry point is `SharpPeriods.PureAtlas.verified` in [PeriodPureAtlas.lean](../PeriodPureAtlas.lean).

For a scheme with two affine opens and a specified overlap, `Two` describes the open immersions, their ranges on scheme points and the two restrictions. `Two.charts` identifies the rings of **any** region presentation on this cover with the affine chart algebras when the marked subscheme is empty. The proof uses the universal property of the scheme regions and the open immersions. The resulting ring isomorphisms make both restriction squares commute. `Two.ofIso` transports the presentation along an isomorphism of schemes.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpureatlas)

</details>

<a name="periodpurespan"></a>

<details>
<summary>Purity from two projective-line charts · <code>PeriodPureSpan</code></summary>

[Lean source](../PeriodPureSpan.lean) · [Supporting files](../PeriodPureSpan/)

[PeriodPureSpan.lean](../PeriodPureSpan.lean) exports `SharpPeriods.PureSpan.verified`.

For a two-open Čech cover, `Absolute` means that the rings in the relative part vanish. The only remaining intersections are the first open, the second open and their overlap. The horizontal differential on the overlap is the second restriction minus the first. On a curve with no forms in degrees greater than one, surjectivity of this differential on functions and injectivity on one-forms imply all the off-diagonal vanishings. This gives strictness, odd-degree vanishing and the Hodge filtration of Tate type.

[periodpurecurve](#periodpurecurve) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpurespan)

</details>

<a name="periodpuretworows"></a>

<details>
<summary>Curve cohomology from affine coordinates · <code>PeriodPureTwoRows</code></summary>

[Lean source](../PeriodPureTwoRows.lean) · [Supporting files](../PeriodPureTwoRows/)

[`SharpPeriods.PureTwoRows.verified`](../PeriodPureTwoRows.lean) computes the Betti
numbers of the actual complex projective line. In degrees 0 and 2 they are 1.
They are zero in all other degrees. The cohomology here is the dual of singular
homology of the fiber over the identity point of the complex base.

[PeriodPureTwoRows/Pair](../PeriodPureTwoRows/Pair.lean) · [PeriodPureTwoRows/Model](../PeriodPureTwoRows/Model.lean) · [PeriodPureTwoRows/Coordinates](../PeriodPureTwoRows/Coordinates.lean) · [PeriodPureTwoRows/Counts](../PeriodPureTwoRows/Counts.lean) · [PeriodPureTwoRows/Dimensions](../PeriodPureTwoRows/Dimensions.lean) · [PeriodPureTwoRows/Line](../PeriodPureTwoRows/Line.lean) · [periodpureproj](#periodpureproj) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpuretworows)

</details>

<a name="periodpureproj"></a>

<details>
<summary>The projective line as an actual smooth proper complex scheme · <code>PeriodPureProj</code></summary>

[Lean source](../PeriodPureProj.lean) · [Supporting files](../PeriodPureProj/)

The declaration `SharpPeriods.PureProj.verified` in [PeriodPureProj.lean](../PeriodPureProj.lean) proves the absolute Hodge assertion for the Proj of the polynomial algebra in two degree-one variables. The theorem also applies to any smooth separated family whose ambient fiber is isomorphic to this scheme and whose relative part at that point is empty.

[PeriodProj/Naturality](../PeriodProj/Naturality.lean) · [PeriodSmoothProjective/Geometry](../PeriodSmoothProjective/Geometry.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpureproj)

</details>

<a name="periodpuretwists"></a>

<details>
<summary>Homogeneous twists on the projective cover · <code>PeriodPureTwists</code></summary>

[Lean source](../PeriodPureTwists.lean) · [Supporting files](../PeriodPureTwists/)

`SharpPeriods.PureTwists.verified` collects the Čech calculation for a standard polynomial grading. Let the number of coordinates be N. A direct sum of line bundles whose twists are strictly between −N and 0 has an exact Čech complex. For complex coefficients, classes in the untwisted scalar complex have representatives given by one common constant on the singleton opens and zero on the larger intersections.

[PeriodPureTwists/Vanishing](../PeriodPureTwists/Vanishing.lean) · [PeriodPureTwists/Fractions](../PeriodPureTwists/Fractions.lean) · [PeriodPureTwists/Product](../PeriodPureTwists/Product.lean) · [PeriodPureTwists/Restriction](../PeriodPureTwists/Restriction.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpuretwists)

</details>

<a name="periodpureeuler"></a>

<details>
<summary>Exterior Euler sequences · <code>PeriodPureEuler</code></summary>

[Lean source](../PeriodPureEuler.lean) · [Supporting files](../PeriodPureEuler/)

`SharpPeriods.PureEuler.verified` gives a short exact sequence on each standard affine intersection in complex projective space. In degree n + 1, its terms are the chart's Kähler forms, the differential forms of weight zero on the homogeneous localization, and the degree n Kähler forms on the chart. The arrows are pullback from the ratio algebra and contraction with the Euler vector field. Both commute with restriction. The result also gives the vanishing of chart forms in degrees greater than the projective dimension.

[PeriodPureEuler/Basis](../PeriodPureEuler/Basis.lean) · [PeriodPureEuler/Ambient](../PeriodPureEuler/Ambient.lean) · [PeriodPureEuler/Retraction](../PeriodPureEuler/Retraction.lean) · [PeriodPureEuler/Contraction](../PeriodPureEuler/Contraction.lean) · [PeriodPureEuler/Logarithm](../PeriodPureEuler/Logarithm.lean) · [PeriodPureEuler/Decomposition](../PeriodPureEuler/Decomposition.lean) · [PeriodPureEuler/Exact](../PeriodPureEuler/Exact.lean) · [PeriodPureEuler/Restriction](../PeriodPureEuler/Restriction.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpureeuler)

</details>

<a name="periodpurebott"></a>

<details>
<summary>Untwisted Hodge cohomology of projective space · <code>PeriodPureBott</code></summary>

[Lean source](../PeriodPureBott.lean) · [Supporting files](../PeriodPureBott/)

For N homogeneous coordinates and 0 ≤ n < N, the Čech complex of Kähler n-forms on the standard ratio charts has a one-dimensional cohomology group in Čech degree n. All its other cohomology groups vanish. The certificate in `SharpPeriods.PureBott.verified` exhibits a non-boundary class supported in degree n. Every closed cochain equals a unique scalar multiple of this class modulo boundaries. This is the untwisted case of the projective space calculation.

[PeriodPureBott/Diagram](../PeriodPureBott/Diagram.lean) · [PeriodPureBott/Connecting](../PeriodPureBott/Connecting.lean) · [PeriodPureBott/Middle](../PeriodPureBott/Middle.lean) · [PeriodPureBott/Constants](../PeriodPureBott/Constants.lean) · [PeriodPureBott/Classes](../PeriodPureBott/Classes.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpurebott)

</details>

<a name="periodpureprojective"></a>

<details>
<summary>Complex projective space in every dimension · <code>PeriodPureProjective</code></summary>

[Lean source](../PeriodPureProjective.lean) · [Supporting files](../PeriodPureProjective/)

`SharpPeriods.PureProjective.verified` applies to the projective scheme of the standard polynomial grading over ℂ, with empty marked part. In every dimension d the structure morphism is smooth and proper. The Betti number in degree k is 1 if k is even and 0 ≤ k ≤ 2d. It is 0 otherwise.

[PeriodPureProjective/Cover](../PeriodPureProjective/Cover.lean) · [PeriodPureProjective/Rows](../PeriodPureProjective/Rows.lean) · [periodpurebott](#periodpurebott) · [periodpurecoordinates](#periodpurecoordinates) · [PeriodPureProjective/Isomorphism](../PeriodPureProjective/Isomorphism.lean) · [PeriodPureProjective/Space](../PeriodPureProjective/Space.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpureprojective)

</details>

<a name="periodpurecompact"></a>

<details>
<summary>Compactness of complex projective points · <code>PeriodPureCompact</code></summary>

[Lean source](../PeriodPureCompact.lean) · [Supporting files](../PeriodPureCompact/)

`SharpPeriods.PureCompact.verified` proves compactness for the complex points of any homogeneous Proj generated by finitely many elements of degree one. It also applies to schemes presented by a closed immersion into projective space. Here compactness concerns the analytic topology on complex points.

[PeriodPureCompact/Box](../PeriodPureCompact/Box.lean) · [PeriodPureCompact/Overlap](../PeriodPureCompact/Overlap.lean) · [PeriodPureCompact/Projective](../PeriodPureCompact/Projective.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpurecompact)

</details>

## Local primitives and holomorphic periods

A [singular cocycle built from local primitives](#periodpuregerms) measures endpoint differences on short edges. On a compact smooth pair, the [trivial intersection of the first Hodge step with its conjugate](#periodpurereality) reduces opposition in degree one to a [dimension equality](#periodpureone).

<a name="periodpuregerms"></a>

<details>
<summary>Integration by local primitives · <code>PeriodPureGerms</code></summary>

[Lean source](../PeriodPureGerms.lean) · [Supporting files](../PeriodPureGerms/)

`SharpPeriods.PureGerms.verified` glues germs of complex functions to a **unique ordinary singular one-cocycle** whenever the differences on overlaps are locally constant. The cocycle on a sufficiently small simplex is the value at the final vertex minus the value at the initial vertex. The coherence condition is necessary in spaces with bases of path-connected neighborhoods. This gives a way to integrate even on continuous paths.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpuregerms)

</details>

<a name="periodpureperiods"></a>

<details>
<summary>Detecting a closed one-form through integration · <code>PeriodPurePeriods</code></summary>

[Lean source](../PeriodPurePeriods.lean) · [Supporting files](../PeriodPurePeriods/)

`SharpPeriods.PurePeriods.verified` concerns a smooth affine algebra over $\mathbb C$ and an algebraic closed one-form $\eta$. Suppose a real function $u$ on the complex points has endpoint differences given by the imaginary parts of the actual integrals of $\eta$ on tame edges. Then $u$ is continuous and satisfies the local maximum principle. If $u$ is locally constant, $\eta=0$ as an algebraic differential form.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpureperiods)

</details>

<a name="periodpurepotential"></a>

<details>
<summary>Holomorphic primitives and the maximum principle · <code>PeriodPurePotential</code></summary>

[Lean source](../PeriodPurePotential.lean) · [Supporting files](../PeriodPurePotential/)

`SharpPeriods.PurePotential.verified` gives a local holomorphic primitive for closed one-forms in an analytic coframe. It also gives the maximum principle for the imaginary part of the primitive, and a compactness argument for globally defined real potentials.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpurepotential)

</details>

<a name="periodpurelocal"></a>

<details>
<summary>Singular representatives of integrated closed one-forms · <code>PeriodPureLocal</code></summary>

[Lean source](../PeriodPureLocal.lean) · [Supporting files](../PeriodPureLocal/)

`SharpPeriods.PureLocal.verified` identifies the first step on absolute degree-one Betti cohomology with an explicit condition on ordinary singular cocycles. It works for Čech diagrams and for any smooth separated quasicompact scheme over the complex numbers with an empty marked subspace and the specified affine cover.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpurelocal)

</details>

<a name="periodpurecharts"></a>

<details>
<summary>Smooth schemes of complex dimension one · <code>PeriodPureCharts</code></summary>

[Lean source](../PeriodPureCharts.lean) · [Supporting files](../PeriodPureCharts/)

`SharpPeriods.PureCharts.verified` constructs a conformal atlas for the complex points of a smooth separated quasicompact curve. On the absolute degree-one Betti space it proves that the intrinsic first step consists of classes having local holomorphic primitives. More precisely, it proves **containment** in the space `PureDisk.periods`. That space is independent of the choice of algebraic charts. When the space of complex points is compact, the first step is isotropic for the singular cup product and every nonzero class in it has nonzero product with its conjugate.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpurecharts)

</details>

<a name="periodpuretangent"></a>

<details>
<summary>Analytic evaluation of Kähler forms · <code>PeriodPureTangent</code></summary>

[Lean source](../PeriodPureTangent.lean) · [Supporting files](../PeriodPureTangent/)

`SharpPeriods.PureTangent.verified` evaluates algebraic functions and differential one-forms on any open affine chart of a scheme with an algebraic conformal atlas. The functions are holomorphic. The value of a form at a complex point is its coefficient in that point's centered coordinate. Local expressions for this field, using the derivative of the coordinate change, are holomorphic.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpuretangent)

</details>

<a name="periodpurereality"></a>

<details>
<summary>No nonzero holomorphic one-form class has real periods · <code>PeriodPureReality</code></summary>

[Lean source](../PeriodPureReality.lean) · [Supporting files](../PeriodPureReality/)

`SharpPeriods.PureReality.verified` proves that in degree one the canonical Hodge step $F^1$ has zero intersection with its conjugate for the integral Betti lattice. The scheme and its closed subspace are smooth over a point. The hypotheses include separatedness, quasi-compactness, and compactness of the analytic complex points. [`PeriodPureCompact`](#periodpurecompact) supplies analytic compactness for closed projective embeddings and standard projective presentations.

[periodpureperiods](#periodpureperiods) · [deligne](deligne.md#perioddelignecech) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpurereality)

</details>

<a name="periodpureone"></a>

<details>
<summary>Opposition in degree one and the rank-two Riemann form · <code>PeriodPureOne</code></summary>

[Lean source](../PeriodPureOne.lean) · [Supporting files](../PeriodPureOne/)

`SharpPeriods.PureOne.verified` proves that on a smooth compact scheme pair over a point, the first Hodge step in degree one has dimension at most half the Betti number. Opposition holds in degree one if and only if equality holds. The compactness hypothesis concerns the analytic complex points as well as the underlying scheme.

[periodpurehyperhodge](#periodpurehyperhodge) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpureone)

</details>

## The sign of the cup product

Start with the [integral cup product on Betti classes](#periodpurecup). The [cup relations on a compact surface](#periodpuredisk) constrain holomorphic periods. With the stated rank and dimension hypotheses, [choosing the sign of a primitive two-cycle](#periodpureriemann) gives an integral Riemann form. Unimodularity is a separate question.

<a name="periodpurecup"></a>

<details>
<summary>Singular cup products of period classes · <code>PeriodPureCup</code></summary>

[Lean source](../PeriodPureCup.lean) · [Supporting files](../PeriodPureCup/)

The theorem `SharpPeriods.PureCup.verified` constructs and characterizes the degree-one cup product on the actual complex Betti spaces of a topological space paired with the empty subspace. No finiteness assumption is needed for the product or its integrality. Where integral homology is finitely generated, the conjugation agrees with that defined by the full Betti lattice.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpurecup)

</details>

<a name="periodpuresurface"></a>

<details>
<summary>Stokes' theorem on compact complex curves · <code>PeriodPureSurface</code></summary>

[Lean source](../PeriodPureSurface.lean) · [Supporting files](../PeriodPureSurface/)

`SharpPeriods.PureSurface.verified` constructs a finite smooth partition of unity subordinate to holomorphic coordinate charts on a compact Hausdorff space. For a real $C^1$ one-form given by compatible local covectors, it proves that the integral of its exterior derivative, computed in these charts with the partition, is zero.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpuresurface)

</details>

<a name="periodpurepositive"></a>

<details>
<summary>The area obstruction for holomorphic primitives · <code>PeriodPurePositive</code></summary>

[Lean source](../PeriodPurePositive.lean) · [Supporting files](../PeriodPurePositive/)

`SharpPeriods.PurePositive.verified` handles holomorphic local primitives on a compact Hausdorff complex curve. Their differences are locally constant on overlaps. Suppose there are real functions $p_i$ in the charts, with no regularity assumed, such that the germs in $y$ of

$$p_i(y)-p_i(x)+\operatorname{Im}\bigl(\overline{f_i(x)}f_i(y)\bigr)$$

agree near each common point $x$. Then the derivatives of all the primitives $f_i$ vanish and the primitives are locally constant.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpurepositive)

</details>

<a name="periodpuredisk"></a>

<details>
<summary>Cup relations for compact Riemann surfaces · <code>PeriodPureDisk</code></summary>

[Lean source](../PeriodPureDisk.lean) · [Supporting files](../PeriodPureDisk/)

For a conformal atlas, `periods` consists of classes represented by singular cocycles that locally measure the change of a holomorphic function between the endpoints of each edge. Theorem `SharpPeriods.PureDisk.verified` proves that this subspace is isotropic for the singular cup product. On a compact Hausdorff surface the product of the conjugate of a nonzero such class with that class is nonzero. In particular the subspace meets its conjugate trivially.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpuredisk)

</details>

<a name="periodpurerotation"></a>

<details>
<summary>A criterion for integral polarization in weight one · <code>PeriodPureRotation</code></summary>

[Lean source](../PeriodPureRotation.lean) · [Supporting files](../PeriodPureRotation/)

[`SharpPeriods.PureRotation.verified`](../PeriodPureRotation.lean) treats
a full integral lattice, its intrinsic complex conjugation, and a filtration
of width one. Its rotation criterion needs three pieces of data.

[PeriodPureRotation/Riemann](../PeriodPureRotation/Riemann.lean) · [PeriodPureRotation/Average](../PeriodPureRotation/Average.lean) · [PeriodPureRotation/Spectrum](../PeriodPureRotation/Spectrum.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpurerotation)

</details>

<a name="periodpureriemann"></a>

<details>
<summary>Orienting the cup product in weight one · <code>PeriodPureRiemann</code></summary>

[Lean source](../PeriodPureRiemann.lean) · [Supporting files](../PeriodPureRiemann/)

`SharpPeriods.PureRiemann.verified` applies to compact Hausdorff spaces with a conformal atlas, finitely generated first and second integral homology, and second Betti number one. If a complex subspace of the first Betti space has local holomorphic primitives and half the ambient dimension, it equals the full holomorphic period subspace. The singular cup product evaluated on a suitably signed primitive second integral homology class gives an integral Riemann form. The bilinear form is unique among these choices. If the subspace is nonzero then the oriented class is also unique modulo torsion.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpureriemann)

</details>

## Purity for smooth projective curves

The [intrinsic curve theorem](#periodpureintrinsic) needs no coordinates as input. [Projection to the line](#periodpureprojection) gives two charts finite over the affine line. In the [two-chart calculation](#periodpureserre), trace duality relates the transition matrices for functions and one-forms, giving the dimensions needed for purity and polarization.

<a name="periodpureintrinsic"></a>

<details>
<summary>Smooth projective complex curves · <code>PeriodPureIntrinsic</code></summary>

[Lean source](../PeriodPureIntrinsic.lean) · [Supporting files](../PeriodPureIntrinsic/)

`SharpPeriods.PureIntrinsic.verified` takes an integral complex scheme `X` smooth of relative dimension one and projective over ℂ. Here `Projective X` means the existence of a closed immersion over ℂ into some ordinary projective space. The theorem produces properness, compactness of the complex points, and `Conclusion X`.

[periodpureembedded](#periodpureembedded) · [periodpureprojection](#periodpureprojection) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpureintrinsic)

</details>

<a name="periodpurecone"></a>

<details>
<summary>Standard graded rings from affine coordinates · <code>PeriodPureCone</code></summary>

[Lean source](../PeriodPureCone.lean) · [Supporting files](../PeriodPureCone/)

[`SharpPeriods.PureCone.verified`](../PeriodPureCone.lean) constructs the
complex algebra generated by `qᵢ t` in `B[t]` for any complex algebra `B`
and any family of elements `qᵢ`.

[PeriodPureCone/Grading](../PeriodPureCone/Grading.lean) · [PeriodPureCone/Affine](../PeriodPureCone/Affine.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpurecone)

</details>

<a name="periodpureembedded"></a>

<details>
<summary>Integral projective schemes · <code>PeriodPureEmbedded</code></summary>

[Lean source](../PeriodPureEmbedded.lean) · [Supporting files](../PeriodPureEmbedded/)

`SharpPeriods.PureEmbedded.verified` accepts an integral complex scheme with a closed immersion in projective space. The ambient space is the Proj of the polynomial ring in `m` variables. The theorem finds a nonempty affine chart of the scheme and presents the **whole scheme** over ℂ as the Proj of a standard graded domain. The transcendence degree of the homogeneous coordinate ring is one greater than that of the chart.

[periodpureintrinsic](#periodpureintrinsic) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpureembedded)

</details>

<a name="periodpurenormalization"></a>

<details>
<summary>Graded Noether normalization · <code>PeriodPureNormalization</code></summary>

[Lean source](../PeriodPureNormalization.lean) · [Supporting files](../PeriodPureNormalization/)

`SharpPeriods.PureNormalization.verified` constructs a system of algebraically independent linear forms in a standard graded complex domain. Their number is both the Krull dimension and the transcendence degree of the ring. The ring is integral over the polynomial algebra on these forms.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpurenormalization)

</details>

<a name="periodpureprojection"></a>

<details>
<summary>Smooth integral projective curves · <code>PeriodPureProjection</code></summary>

[Lean source](../PeriodPureProjection.lean) · [Supporting files](../PeriodPureProjection/)

`SharpPeriods.PureProjection.verified` proves the pure Hodge conclusion for the smooth Proj of any standard graded complex domain of finite type and Krull dimension two. Transcendence degree two can be used instead. The result includes strictness of the intrinsic form filtration, the Hodge numbers for some genus, polarized integral Hodge structures in every degree, and realization of the degree-one polarization by the signed singular cup product. It transfers along isomorphisms, including to absolute smooth fibers.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpureprojection)

</details>

<a name="periodpureduo"></a>

<details>
<summary>Curves covered by two possibly different affine schemes · <code>PeriodPureDuo</code></summary>

[Lean source](../PeriodPureDuo.lean) · [Supporting files](../PeriodPureDuo/)

`SharpPeriods.PureDuo.verified` accepts an affine cover by two opens and their affine overlap, specified by algebra maps that may have different source rings. The two dimension computations in `Data` refer to ordinary kernels and cokernels of the restriction differences on functions and one-forms. With the stated smoothness, dimension, separation and compactness assumptions these computations imply the integral Hodge theorem in all degrees including the singular cup polarization.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpureduo)

</details>

<a name="periodpureextension"></a>

<details>
<summary>Compatible bases on the overlap · <code>PeriodPureExtension</code></summary>

[Lean source](../PeriodPureExtension.lean) · [Supporting files](../PeriodPureExtension/)

`SharpPeriods.PureExtension.verified` supplies the two families of bases needed by `PureSerre`. It starts with finite faithful algebras over the polynomial ring that are domains. As modules over the principal ideal domain they are free. On the overlap the homomorphisms preserve the base coordinates, are injective, and allow denominators to be cleared by powers of the coordinate. The proof clears denominators to show that the images of each basis still form a basis over the Laurent polynomial ring. Reindexing identifies the two basis index sets.

</details>

<a name="periodpurefiniteline"></a>

<details>
<summary>One-forms in a finite extension of a line · <code>PeriodPureFiniteLine</code></summary>

[Lean source](../PeriodPureFiniteLine.lean) · [Supporting files](../PeriodPureFiniteLine/)

`SharpPeriods.PureFiniteLine.verified` treats a finite free extension of complex domains. The base has a free Kähler module of rank one. The Kähler module of the extension is projective, as it is for a smooth algebra.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpurefiniteline)

</details>

<a name="periodpuretrace"></a>

<details>
<summary>Trace of Kähler differentials · <code>PeriodPureTrace</code></summary>

[Lean source](../PeriodPureTrace.lean) · [Supporting files](../PeriodPureTrace/)

`SharpPeriods.PureTrace.verified` constructs an algebra-linear map from absolute Kähler differentials of a finite free algebra to its dual over the base. It takes a derivation `d` on the base and uses multiplication matrices `ρ` in a basis. The formula on generators is `dx ↦ (y ↦ tr(ρ(y) dρ(x)))`.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpuretrace)

</details>

<a name="periodpuredifferent"></a>

<details>
<summary>Perfect trace duality over an affine line · <code>PeriodPureDifferent</code></summary>

[Lean source](../PeriodPureDifferent.lean) · [Supporting files](../PeriodPureDifferent/)

`SharpPeriods.PureDifferent.verified` identifies the module of algebraic one-forms on a smooth complex domain, finite free over the polynomial or Laurent polynomial ring, with its dual over that ring. The isomorphism is the explicit matrix trace of `PureTrace`. The conclusion holds at ramification points as well.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpuredifferent)

</details>

<a name="periodpurebirkhoff"></a>

<details>
<summary>Birkhoff–Grothendieck factorization · <code>PeriodPureBirkhoff</code></summary>

[Lean source](../PeriodPureBirkhoff.lean) · [Supporting files](../PeriodPureBirkhoff/)

`SharpPeriods.PureBirkhoff.verified` takes any invertible square matrix `A` over the complex Laurent polynomial ring. It constructs invertible polynomial matrices `W,E` and integers `dᵢ` such that `A(t) E(1/t) = W(t) diag(t^dᵢ)`.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpurebirkhoff)

</details>

<a name="periodpurelaurent"></a>

<details>
<summary>Split coherent cohomology over the projective line · <code>PeriodPureLaurent</code></summary>

[Lean source](../PeriodPureLaurent.lean) · [Supporting files](../PeriodPureLaurent/)

Theorem `SharpPeriods.PureLaurent.verified` computes the kernels and cokernels of a finite direct sum of two-chart Laurent twist differentials. Taking the dual degrees and subtracting two exchanges the two dimensions. When a curve's functions and one-forms admit these two coordinate descriptions and the space of global functions has dimension one, this gives the four row dimensions needed for the integral Hodge theorem.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpurelaurent)

</details>

<a name="periodpureserre"></a>

<details>
<summary>Curves finite over the projective line · <code>PeriodPureSerre</code></summary>

[Lean source](../PeriodPureSerre.lean) · [Supporting files](../PeriodPureSerre/)

`SharpPeriods.PureSerre.verified` proves the coherent dimension table and Hodge conclusions from a two-chart presentation by smooth integral algebras. The algebraic input `Raw` consists of bases over the line on each chart which are still bases over the punctured line on the intersection. Its transitions preserve the two base maps `x ↦ t` and `x ↦ 1/t`.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpureserre)

</details>

## Explicit equations and examples

Use the [reciprocal hyperelliptic models](#periodpurehyperhodge) for examples in each genus. For a [monic cover](#periodpuremonicproj) or a [plane curve](#periodpureplane), check the smoothness criterion before using the Hodge conclusions.

<a name="periodpurecurve"></a>

<details>
<summary>Free Kähler differentials and affine transitions for curves · <code>PeriodPureCurve</code></summary>

[Lean source](../PeriodPureCurve.lean) · [Supporting files](../PeriodPureCurve/)

The declaration `SharpPeriods.PureCurve.verified` in [PeriodPureCurve.lean](../PeriodPureCurve.lean) records the algebra used in the curve calculations.

For an algebra whose Kähler module has a specified generator and dual derivation, the complex in degrees zero and one identifies with two copies of the algebra. Its differential is the derivation, and higher form modules vanish. Pullback acts on degree-one coefficients by the chain rule. The proofs apply to the ordinary form modules used by the integration comparison.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpurecurve)

</details>

<a name="periodpuredouble"></a>

<details>
<summary>Differentials on a quadratic curve · <code>PeriodPureDouble</code></summary>

[Lean source](../PeriodPureDouble.lean) · [Supporting files](../PeriodPureDouble/)

[`SharpPeriods.PureDouble.verified`](../PeriodPureDouble.lean) treats a ring
of the form `R[y]/(y² − f)`, implemented as `QuadraticAlgebra R f 0`.
Start with a Kähler generator on `R`, with dual derivation `D`, and
Bézout coefficients for `f` and `D(f)/2`.

[PeriodPureDouble/Algebra](../PeriodPureDouble/Algebra.lean) · [PeriodPureDouble/Derivation](../PeriodPureDouble/Derivation.lean) · [PeriodPureDouble/Generator](../PeriodPureDouble/Generator.lean) · [PeriodPureDouble/Transition](../PeriodPureDouble/Transition.lean) · [PeriodPureDouble/Smooth](../PeriodPureDouble/Smooth.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpuredouble)

</details>

<a name="periodpurehyperelliptic"></a>

<details>
<summary>Reciprocal hyperelliptic coordinates · <code>PeriodPureHyperelliptic</code></summary>

[Lean source](../PeriodPureHyperelliptic.lean) · [Supporting files](../PeriodPureHyperelliptic/)

[`SharpPeriods.PureHyperelliptic.verified`](../PeriodPureHyperelliptic.lean)
computes the canonical Betti filtration for a smooth separated quasi-compact
complex scheme with the indicated two affine charts and empty marked part.
The chart transition sends `x` to `1/x` and `y` to `y/x^(g+1)`.
Both charts have equation `y² = f(x)`. The branch polynomial is reciprocal
of weight `2g+2` and admits Bézout coefficients for `f` and `f'/2`.

[PeriodPureHyperelliptic/Branch](../PeriodPureHyperelliptic/Branch.lean) · [PeriodPureHyperelliptic/Polynomial](../PeriodPureHyperelliptic/Polynomial.lean) · [PeriodPureHyperelliptic/Deltas](../PeriodPureHyperelliptic/Deltas.lean) · [PeriodPureHyperelliptic/Rows](../PeriodPureHyperelliptic/Rows.lean) · [PeriodPureHyperelliptic/Degeneration](../PeriodPureHyperelliptic/Degeneration.lean) · [PeriodPureHyperelliptic/Strict](../PeriodPureHyperelliptic/Strict.lean) · [PeriodPureHyperelliptic/Highest](../PeriodPureHyperelliptic/Highest.lean) · [PeriodPureHyperelliptic/Holomorphic](../PeriodPureHyperelliptic/Holomorphic.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpurehyperelliptic)

</details>

<a name="periodpurehyperscheme"></a>

<details>
<summary>Projective quadratic curves in every genus · <code>PeriodPureHyperScheme</code></summary>

[Lean source](../PeriodPureHyperScheme.lean) · [Supporting files](../PeriodPureHyperScheme/)

[`SharpPeriods.PureHyperScheme.verified`](../PeriodPureHyperScheme.lean)
constructs a smooth proper complex projective scheme for every reciprocal
branch polynomial in [PeriodPureHyperelliptic](#periodpurehyperelliptic).
The example `y² = x^(2g+2) + 1` has no input hypotheses on the natural number
`g`. The theorem proves strictness of the de Rham filtration and the Betti
and Hodge numbers of the actual scheme.

[PeriodPureHyperScheme/Coordinates](../PeriodPureHyperScheme/Coordinates.lean) · [PeriodPureHyperScheme/Equations](../PeriodPureHyperScheme/Equations.lean) · [PeriodPureHyperScheme/Ratios](../PeriodPureHyperScheme/Ratios.lean) · [PeriodPureHyperScheme/Images](../PeriodPureHyperScheme/Images.lean) · [PeriodPureHyperScheme/Atlas](../PeriodPureHyperScheme/Atlas.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpurehyperscheme)

</details>

<a name="periodpurehyperhodge"></a>

<details>
<summary>Polarized Hodge structures in every genus · <code>PeriodPureHyperHodge</code></summary>

[Lean source](../PeriodPureHyperHodge.lean) · [Supporting files](../PeriodPureHyperHodge/)

[PureHyperHodge.verified](../PeriodPureHyperHodge.lean) proves opposedness and integral polarizability in all degrees for the smooth projective models of $y^2=x^{2g+2}+1$ with $g\ge0$ and $y^2=x^{2g+1}+x$ with $g\ge1$.

[periodpurehyperscheme](#periodpurehyperscheme) · [PeriodPureHyperHodge/Scale](../PeriodPureHyperHodge/Scale.lean) · [PeriodPureHyperHodge/Rotation](../PeriodPureHyperHodge/Rotation.lean) · [PeriodPureHyperHodge/Action](../PeriodPureHyperHodge/Action.lean) · [PeriodPureHyperHodge/Criterion](../PeriodPureHyperHodge/Criterion.lean) · [periodpurerotation](#periodpurerotation) · [PeriodPureHyperHodge/Examples](../PeriodPureHyperHodge/Examples.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpurehyperhodge)

</details>

<a name="periodpurepolar"></a>

<details>
<summary>Integral cup product polarizations for curves · <code>PeriodPurePolar</code></summary>

[Lean source](../PeriodPurePolar.lean) · [Supporting files](../PeriodPurePolar/)

`SharpPeriods.PurePolar.verified` applies in every genus to every branch polynomial in `PureHyperelliptic.Data`. No symmetry of the cohomology or lattice beyond the specified reciprocal chart presentation is required. The schemes have strict form filtrations and integral polarized Hodge structures in every degree. In degree one the first step equals **all** singular period classes with local holomorphic primitives in algebraic coordinates. The actual weight-one polarization is the singular cup product evaluated on an oriented primitive second integral homology class. The result transfers along isomorphisms of schemes and to geometric fibers with empty marked subscheme.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpurepolar)

</details>

<a name="periodpureadjunction"></a>

<details>
<summary>The Jacobian criterion and a regular generator of the canonical module · <code>PeriodPureAdjunction</code></summary>

[Lean source](../PeriodPureAdjunction.lean) · [Supporting files](../PeriodPureAdjunction/)

`SharpPeriods.PureAdjunction.verified` treats a polynomial relation in one variable over a complex algebra with a free Kähler differential generated by a single prescribed form. Over a smooth base, if the relation is a non-zero-divisor, the quotient is smooth exactly when the two partial derivatives generate its unit ideal. These are the derivative along the dual base derivation and the ordinary polynomial derivative. A monic relation satisfies the non-zero-divisor condition.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpureadjunction)

</details>

<a name="periodpuremonic"></a>

<details>
<summary>Smooth monic covers of the projective line · <code>PeriodPureMonic</code></summary>

[Lean source](../PeriodPureMonic.lean) · [Supporting files](../PeriodPureMonic/) · `SharpPeriods.PureMonic.verified`

A `Data m d` consists of two monic equations of degree `m+1` in a second variable, with polynomial coefficients in the first variable. They agree after the substitution `(x,y) ↦ (1/x,y/x^d)` and multiplication by the indicated Laurent monomial. The weight `d` is positive.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpuremonic)

</details>

<a name="periodpuremonicproj"></a>

<details>
<summary>Projective models of reciprocal monic equations · <code>PeriodPureMonicProj</code></summary>

[Lean source](../PeriodPureMonicProj.lean) · [Supporting files](../PeriodPureMonicProj/)

`SharpPeriods.PureMonicProj.verified` constructs a proper standard graded Proj for every `PureMonic.Data m d`. It proves that the Jacobian condition is equivalent to smoothness and gives the integral Hodge conclusions for each smooth model. The transfer statements work for isomorphic schemes and smooth absolute fibers.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpuremonicproj)

</details>

<a name="periodpureplane"></a>

<details>
<summary>Smooth projective plane curves · <code>PeriodPurePlane</code></summary>

[Lean source](../PeriodPurePlane.lean) · [Supporting files](../PeriodPurePlane/)

`SharpPeriods.PurePlane.verified` applies to every nonzero homogeneous equation of positive degree in three complex variables. It constructs the ordinary graded quotient of the polynomial ring by the principal ideal, takes its scheme Proj, and proves properness. For each smooth such scheme it proves the integral Hodge theorem in all degrees, including strictness and the signed cup polarization in degree one. The genus satisfies `2g = (deg F−1)(deg F−2)`. The same conclusions apply to isomorphic fibers and to other standard graded presentations of the coordinate algebra.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpureplane)

</details>

<a name="periodpurefermat"></a>

<details>
<summary>Fermat plane curves · <code>PeriodPureFermat</code></summary>

[Lean source](../PeriodPureFermat.lean) · [Supporting files](../PeriodPureFermat/)

`SharpPeriods.PureFermat.verified` gives unconditional smooth projective examples of the plane curve theorem in every positive degree. The equation is `X₀^(m+1)+X₁^(m+1)+X₂^(m+1)`. On both charts the Jacobian coordinates generate the unit ideal, by the equation and invertibility of the degree in `ℂ`. The genus formula, integral Hodge structures and signed degree-one polarization then follow from `PurePlane`.

</details>

## Punctures, winding and residues

On a punctured disc, a [single loop](#periodpuremeridian) detects the degree-one class. On a punctured smooth projective integral curve, the [integral loop periods](#periodpureindex) fill the lattice of integer tuples with sum zero. [Differentials of the third kind](#periodpurethirdkind) realize prescribed complex residues exactly when their sum is zero.

<a name="periodpurecomplement"></a>

<details>
<summary>Puncturing a complex scheme · <code>PeriodPureComplement</code></summary>

[Lean source](../PeriodPureComplement.lean) · [Supporting files](../PeriodPureComplement/)

`SharpPeriods.PureComplement.verified` treats the removal of a finite set of complex points from any finite-type complex scheme. It identifies the complex points of the open subscheme with the topological complement by a homeomorphism over the ambient scheme.

`Finiteness` obtains finite generation of integral Betti homology in all degrees. `Pullback` identifies the dual complex Betti groups and their integral lattices by actual pullback of singular cochains. Compatibility with complex conjugation is recorded in degree one.

</details>

<a name="periodpuremeridian"></a>

<details>
<summary>The punctured disk · <code>PeriodPureMeridian</code></summary>

[Lean source](../PeriodPureMeridian.lean) · [Supporting files](../PeriodPureMeridian/)

`SharpPeriods.PureMeridian.verified` computes ordinary singular cohomology in degree one on a punctured disk in any topological space. Evaluation on a positively oriented meridian is a complex linear isomorphism with ℂ. It carries the integral Betti lattice onto ℤ and commutes with complex conjugation. The meridian joins the lower and upper imaginary radii through one slit domain and returns through the other. The proof works with two continuous singular edges, with their common boundary cancelling.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpuremeridian)

</details>

<a name="periodpuremarks"></a>

<details>
<summary>Restriction across punctures · <code>PeriodPureMarks</code></summary>

[Lean source](../PeriodPureMarks.lean) · [Supporting files](../PeriodPureMarks/)

`SharpPeriods.PureMarks.verified` applies to a conformal atlas and an arbitrary finite set of points. The map from ordinary singular cohomology in degree one to that of the complement is injective. Its image is the kernel of the simultaneous meridian period evaluations. In that image, integrality is equivalent to integrality in the compactification. All evaluations of integral classes are integers. The evaluations commute with complex conjugation and are independent of the radii for a fixed atlas.

[periodpuremeridian](#periodpuremeridian) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpuremarks)

</details>

<a name="periodpureresidues"></a>

<details>
<summary>The total residue · <code>PeriodPureResidues</code></summary>

[Lean source](../PeriodPureResidues.lean) · [Supporting files](../PeriodPureResidues/)

On any compact Hausdorff space with a conformal atlas, remove a finite set of points. `SharpPeriods.PureResidues.verified.total` proves that for **every ordinary singular cohomology class of degree one** on the complement, the sum of all its meridian periods is zero. Equivalently the sum of the logarithmic coefficients is zero. No assumptions about algebraicity, genus, holomorphic representatives or rationality enter the theorem.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpureresidues)

</details>

<a name="periodpureindex"></a>

<details>
<summary>Integral meridian periods · <code>PeriodPureIndex</code></summary>

[Lean source](../PeriodPureIndex.lean) · [Supporting files](../PeriodPureIndex/)

`SharpPeriods.PureIndex.verified` identifies the image of the Betti lattice on the punctured surface under meridian evaluation with the **entire** subgroup of integer vectors of sum zero. Its kernel on this lattice is the image of integral cohomology of the compact surface. A smooth integral projective complex curve meets the connectedness requirement by the degree-zero comparison.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpureindex)

</details>

<a name="periodpurevaluation"></a>

<details>
<summary>Local regularity of a meromorphic differential · <code>PeriodPureValuation</code></summary>

[Lean source](../PeriodPureValuation.lean) · [Supporting files](../PeriodPureValuation/)

`SharpPeriods.PureValuation.verified` compares algebraic and analytic regularity at a complex point of an affine chart of an algebraic curve. A jet supplies an element w generating the maximal ideal after multiplication by an element s that equals 1 at the point. The parameter data in the two affine charts of a projective curve supply such jets at every complex point.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpurevaluation)

</details>

<a name="periodpureresiduelift"></a>

<details>
<summary>Realization of an affine residue · <code>PeriodPureResidueLift</code></summary>

[Lean source](../PeriodPureResidueLift.lean) · [Supporting files](../PeriodPureResidueLift/)

`SharpPeriods.PureResidueLift.verified.lift` starts with a regular function $q$ on an open affine chart of a complex curve. Assume the zero set is finite and contains the prescribed point. The proof constructs an algebraic expression $`p\,dq/q`$ with residue one there and zero at all other points of the chart. It also proves finiteness of all fibers of a finite free projection to the affine line.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpureresiduelift)

</details>

<a name="periodpureprincipal"></a>

<details>
<summary>Matching the two local expressions · <code>PeriodPurePrincipal</code></summary>

[Lean source](../PeriodPurePrincipal.lean) · [Supporting files](../PeriodPurePrincipal/)

`SharpPeriods.PurePrincipal.verified.principal` constructs a rational differential on each of two affine charts of a projected curve, with residue one at a specified point and zero at all other points. On the overlap their difference is an algebraic regular one-form. The difference is computed in the Kähler module after clearing both denominators. The analytic values agree with that calculation wherever the denominators are nonzero.

[periodpurethirdkind](#periodpurethirdkind) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpureprincipal)

</details>

<a name="periodpurethirdkind"></a>

<details>
<summary>Differentials of the third kind · <code>PeriodPureThirdKind</code></summary>

[Lean source](../PeriodPureThirdKind.lean) · [Supporting files](../PeriodPureThirdKind/)

`SharpPeriods.PureThirdKind.verified` proves that a prescribed tuple of simple residues on a finite subset of any smooth integral projective complex curve is realizable precisely when its sum is zero. This includes the empty subset. The theorem constructs both an algebraic presentation and an analytic atlas, and works with every such choice.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpurethirdkind)

</details>

<a name="periodpuretate"></a>

<details>
<summary>Polarization by period coordinates · <code>PeriodPureTate</code></summary>

[Lean source](../PeriodPureTate.lean) · [Supporting files](../PeriodPureTate/)

`SharpPeriods.PureTate.verified` computes the dimension of the zero-sum hyperplane of a finite set, including the empty set. A full lattice with injective complex period coordinates that respect complex conjugation and take integral values has a weight-two Tate polarization given by the ordinary bilinear dot product.

</details>

## The two filtrations on a marked open curve

Start with the [absolute open curve](#periodpureopen), then [allow relative endpoints](#periodpurepunctured). The first Hodge step is given by differentials with at most simple poles at the punctures. The [all-degree comparison](#periodpureall) addresses independence of the compactification and pullback by maps of marked curves.

<a name="periodpurelogarithm"></a>

<details>
<summary>The degree-one logarithmic Hodge step · <code>PeriodPureLogarithm</code></summary>

[Lean source](../PeriodPureLogarithm.lean) · [Supporting files](../PeriodPureLogarithm/)

For a conformal atlas `A` and finite set of points `M`, `SharpPeriods.PureLogarithm.flag A M` consists of the ordinary Betti classes with locally holomorphic primitives, allowing an added multiple of a branch of the logarithm of the centered coordinate at each mark. All representatives are ordinary singular cocycles on the complement.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpurelogarithm)

</details>

<a name="periodpurepole"></a>

<details>
<summary>Changing coordinates at a puncture · <code>PeriodPurePole</code></summary>

[Lean source](../PeriodPurePole.lean) · [Supporting files](../PeriodPurePole/)

`SharpPeriods.PurePole.verified.invariance` proves that both the logarithmic Hodge step and the meridian period map are independent of the compatible conformal atlas. At a puncture the two centered coordinates differ by multiplication by a holomorphic unit. The difference of their logarithmic derivatives is holomorphic, so their primitives differ by a holomorphic function up to locally constant branch terms. This argument preserves the meridian evaluations even on classes without logarithmic representatives.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpurepole)

</details>

<a name="periodpureuniqueness"></a>

<details>
<summary>Logarithmic integrals on all edges · <code>PeriodPureUniqueness</code></summary>

[Lean source](../PeriodPureUniqueness.lean) · [Supporting files](../PeriodPureUniqueness/)

`SharpPeriods.PureUniqueness.verified` shows that every value of the logarithmic integrating cocycle on the punctured surface is determined by its absolute periods. Vanishing meridian periods give local holomorphic primitives across all punctures. These primitives determine a compact singular cocycle. Its compact period class vanishes by injectivity of restriction. The area calculation using Stokes forces each primitive to be locally constant. Subdivision then gives vanishing on every singular edge.

This also determines the integrals between distinct points used for relative cohomology.

</details>

<a name="periodpureanalytic"></a>

<details>
<summary>Algebraicity of the logarithmic Hodge flag · <code>PeriodPureAnalytic</code></summary>

[Lean source](../PeriodPureAnalytic.lean) · [Supporting files](../PeriodPureAnalytic/)

`SharpPeriods.PureAnalytic.verified` characterizes every class in the first step of the open-curve Hodge filtration. On any two-chart presentation from [`PeriodPureThirdKind`](#periodpurethirdkind), the class is given by integrating a pair of compatible fractions of algebraic Kähler differentials with at most simple analytic poles. The residues are uniquely specified by the meridian periods divided by 2πi.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpureanalytic)

</details>

<a name="periodpureramified"></a>

<details>
<summary>Ramification and the period around a puncture · <code>PeriodPureRamified</code></summary>

[Lean source](../PeriodPureRamified.lean) · [Supporting files](../PeriodPureRamified/)

`SharpPeriods.PureRamified.verified` proves that an algebraic map between smooth integral projective curves carrying the source complement into the target complement respects the logarithmic Hodge filtration.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpureramified)

</details>

<a name="periodpureexact"></a>

<details>
<summary>Two consecutive weights · <code>PeriodPureExact</code></summary>

[Lean source](../PeriodPureExact.lean) · [Supporting files](../PeriodPureExact/)

`SharpPeriods.PureExact.verified` constructs a graded-polarized mixed Hodge structure from a short exact sequence of complex vector spaces. The two ends have polarized pure structures of consecutive weights. The middle filtration has finite bounds and induces the given Hodge filtrations on the subspace and quotient. The lattice on the first end is exactly the inverse image of the middle lattice, and that on the last end is its image.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpureexact)

</details>

<a name="periodpureopen"></a>

<details>
<summary>Mixed Hodge structures on open curves · <code>PeriodPureOpen</code></summary>

[Lean source](../PeriodPureOpen.lean) · [Supporting files](../PeriodPureOpen/)

`SharpPeriods.PureOpen.verified` starts with any smooth integral projective complex curve and any finite set of points, possibly empty. On the actual degree-one Betti cohomology of the complement, `F` has the periods of logarithmic differentials in step one. `W` has the pullback of the compact curve in weight one. The atlas and the meridians may be chosen arbitrarily within their stated conditions. The resulting steps and meridian period map are independent of these choices. [`PeriodPureComplement`](#periodpurecomplement) identifies this cohomology with that of the open subscheme.

[periodpurethirdkind](#periodpurethirdkind) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpureopen)

</details>

<a name="periodpureendpoint"></a>

<details>
<summary>Extensions by endpoint classes · <code>PeriodPureEndpoint</code></summary>

[Lean source](../PeriodPureEndpoint.lean) · [Supporting files](../PeriodPureEndpoint/)

`SharpPeriods.PureEndpoint.verified` handles an integral surjection onto an effective mixed Hodge structure with positive weights and Hodge steps from zero to one. The first step upstairs is a subspace mapping isomorphically to the first step downstairs. The resulting weight-zero subspace is exactly the kernel. For nonnegative weights the filtration is the inverse image of the filtration downstairs. The proof checks rationality using the integral equations for a kernel and opposition using strict projection of both conjugate flags.

Here integral surjection means surjectivity over the complex numbers together with preservation of the integral lattice. No choice of complementary rational subspace is required.

</details>

<a name="periodpurerelative"></a>

<details>
<summary>Relative periods on open curves · <code>PeriodPureRelative</code></summary>

[Lean source](../PeriodPureRelative.lean) · [Supporting files](../PeriodPureRelative/)

`SharpPeriods.PureRelative.verified` lets one mark points on an open curve and integrate logarithmic differentials between them. The starting data are the actual mixed Hodge result for the punctured compact surface, a homeomorphism identifying the ambient space of the relative pair with the complement, discrete marks, and the full integral Betti lattice of the pair.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpurerelative)

</details>

<a name="periodpurelogorder"></a>

<details>
<summary>Algebraic logarithmic forms and relative periods · <code>PeriodPureLogOrder</code></summary>

[Lean source](../PeriodPureLogOrder.lean) · [Supporting files](../PeriodPureLogOrder/)

`SharpPeriods.PureLogOrder.verified` identifies the first Hodge step of a marked smooth open curve using algebraic pole conditions. The ambient curve is smooth, integral and projective over ℂ. The test applies to every presentation in [`PeriodPureThirdKind`](#periodpurethirdkind).

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpurelogorder)

</details>

<a name="periodpurepunctured"></a>

<details>
<summary>Marked smooth open curves · <code>PeriodPurePunctured</code></summary>

[Lean source](../PeriodPurePunctured.lean) · [Supporting files](../PeriodPurePunctured/)

For a smooth integral projective curve over ℂ, remove any finite set of points and mark any finite subset of the complement. `SharpPeriods.PurePunctured.verified` supplies a graded-polarizable mixed Hodge structure on the actual degree-one relative Betti group of the open scheme. Both sets may be empty. Every class in the first step is the integral over relative cycles of an algebraic differential with at most simple analytic poles at the omitted points. Its residues are the absolute meridian periods divided by 2πi.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpurepunctured)

</details>

<a name="periodpurepairlattice"></a>

<details>
<summary>Relative integral periods · <code>PeriodPurePairLattice</code></summary>

[Lean source](../PeriodPurePairLattice.lean) · [Supporting files](../PeriodPurePairLattice/)

`SharpPeriods.PurePairLattice.verified` computes the rank of relative H¹ and proves that its Betti lattice realizes every integer vector of puncture periods with sum zero.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpurepairlattice)

</details>

<a name="periodpurehigher"></a>

<details>
<summary>Higher Betti groups of a punctured curve · <code>PeriodPureHigher</code></summary>

[Lean source](../PeriodPureHigher.lean) · [Supporting files](../PeriodPureHigher/)

`SharpPeriods.PureHigher.verified` proves surjectivity of restriction in degrees at least two across any finite set of points on a regular Hausdorff conformal surface. In the compact case, puncturing at a single point kills a nonzero class in degree two. For a compact curve with second Betti number one, any nonempty set of punctures consequently leaves zero degree-two cohomology.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpurehigher)

</details>

<a name="periodpureall"></a>

<details>
<summary>All degrees and all morphisms of marked smooth open curves · <code>PeriodPureAll</code></summary>

[Lean source](../PeriodPureAll.lean) · [Supporting files](../PeriodPureAll/)

`SharpPeriods.PureAll.verified` gives a canonical effective mixed Hodge structure with integral graded polarizations in every relative cohomological degree for every closed algebraic marking of a curve with a smooth integral projective compactification. The marking on complex points is finite or the entire curve. `PurePunctured.complement` supplies the compactification for the complement of any finite subset of a smooth integral projective curve.

[periodpurepunctured](#periodpurepunctured) · [deligne](deligne.md#perioddeligneproperextension) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpureall)

</details>

<a name="periodpurecompactpair"></a>

<details>
<summary>Agreement for a marked projective curve · <code>PeriodPureCompactPair</code></summary>

[Lean source](../PeriodPureCompactPair.lean) · [Supporting files](../PeriodPureCompactPair/)

`SharpPeriods.PureCompactPair.verified` identifies the mixed structures on every relative Betti group of a smooth integral projective complex curve with finitely many marked points.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpurecompactpair)

</details>

<a name="periodpureexcised"></a>

<details>
<summary>Relative pullback along a curve compactification · <code>PeriodPureExcised</code></summary>

[Lean source](../PeriodPureExcised.lean) · [Supporting files](../PeriodPureExcised/)

`SharpPeriods.PureExcised.verified` treats a smooth open curve with a smooth projective compactification. A finite marking on the compact curve contains the image of an arbitrary finite marking on the open curve.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpureexcised)

</details>

## Duality with the marked compactification

For a smooth integral projective curve and a finite set of points, [pair relative classes with classes on the complement](#periodpurelink). The [cup duality theorem](#periodpurelinkdual) is perfect over the complex numbers and identifies the filtrations by annihilators. The [integrality statement](#periodpurelinkintegral) concerns values on the lattices.

<a name="periodpurelink"></a>

<details>
<summary>Relative cup product with the complement · <code>PeriodPureLink</code></summary>

[Lean source](../PeriodPureLink.lean) · [Supporting files](../PeriodPureLink/)

`SharpPeriods.PureLink.verified` constructs the pairing from H¹(X,D) × H¹(X∖D) to H²(X) for a finite set D on a complex curve. It also proves a topological naturality theorem for arbitrary pairs carrying representatives of this product.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpurelink)

</details>

<a name="periodpurelinkendpoint"></a>

<details>
<summary>Endpoint classes and the compact part · <code>PeriodPureLinkEndpoint</code></summary>

[Lean source](../PeriodPureLinkEndpoint.lean) · [Supporting files](../PeriodPureLinkEndpoint/)

`SharpPeriods.PureLinkEndpoint.verified` identifies the annihilator of the kernel of H¹(X,D) → H¹(X) under the pairing with H¹(X∖D). It is precisely the image of H¹(X) in H¹(X∖D).

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpurelinkendpoint)

</details>

<a name="periodpurelinkhodge"></a>

<details>
<summary>Isotropy of the relative and logarithmic Hodge steps · <code>PeriodPureLinkHodge</code></summary>

[Lean source](../PeriodPureLinkHodge.lean) · [Supporting files](../PeriodPureLinkHodge/)

`SharpPeriods.PureLinkHodge.verified` proves vanishing of the relative cup product when the relative class on the compact curve is represented by holomorphic primitives and the class on the open curve belongs to the logarithmic Hodge step.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpurelinkhodge)

</details>

<a name="periodpurelinkintegral"></a>

<details>
<summary>Integral relative cup product · <code>PeriodPureLinkIntegral</code></summary>

[Lean source](../PeriodPureLinkIntegral.lean) · [Supporting files](../PeriodPureLinkIntegral/)

`SharpPeriods.PureLinkIntegral.verified` proves that pairing integral relative and open classes gives an integral two-class of the compact curve.

`Subdivision` checks integrality of the mesh of a simplex by its recursive coning and face formula. Iterating the subdivision of any integral chain preserves the integrality of its evaluations against an integer-valued cochain.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpurelinkintegral)

</details>

<a name="periodpurelinkdual"></a>

<details>
<summary>Cup duality for the open curve and its marked compactification · <code>PeriodPureLinkDual</code></summary>

[Lean source](../PeriodPureLinkDual.lean) · [Supporting files](../PeriodPureLinkDual/)

`SharpPeriods.PureLinkDual.verified` identifies H¹(U,ℂ) with the dual of H¹(X,D,ℂ) for a smooth integral open curve with smooth projective compactification X and puncture set D. The identification is evaluation of the relative cup product on an oriented primitive integral two-cycle. Such a cycle exists, and the theorem holds for each choice.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpurelinkdual)

</details>

## Labeled marks and poles on a line

Compute the [integral periods on circles and paths](#periodmarkedline), then follow the basis as the marks and poles move. With infinity removed, at least one mark and all labeled sections disjoint on the base, the [boundary theorem](#periodmarkedadmissibility) allows collisions at the boundary. The [limit calculation](#periodmarkedlimit) uses the orders of marked ratios on a disc.

<a name="periodpathcocycles"></a>

<details>
<summary>Path cocycles and logarithmic periods · <code>PeriodPathCocycles</code></summary>

[Lean source](../PeriodPathCocycles.lean) · [Supporting files](../PeriodPathCocycles/)

A function on continuous paths with values in an abelian group is
closed if it vanishes on the alternating boundary of each singular
triangle. [Square](../PeriodPathCocycles/Square.lean) and [Contract](../PeriodPathCocycles/Contract.lean) prove
the homotopy formula and produce primitives on contractible spaces.
[Union](../PeriodPathCocycles/Union.lean) proves the gluing rule on open sets without any
continuity hypothesis on the function on paths.

[PeriodPathCocycles/Logarithm](../PeriodPathCocycles/Logarithm.lean) · [PeriodPathCocycles/Period](../PeriodPathCocycles/Period.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpathcocycles)

</details>

<a name="periodpathhomology"></a>

<details>
<summary>Paths in ordinary relative singular homology · <code>PeriodPathHomology</code></summary>

[Lean source](../PeriodPathHomology.lean) · [Supporting files](../PeriodPathHomology/)

[Simplices](../PeriodPathHomology/Simplices.lean) and [Cycle](../PeriodPathHomology/Cycle.lean) place continuous
loops and paths between marked points in the singular chain complex
of the pair, over any commutative ring. [Functional](../PeriodPathHomology/Functional.lean)
descends a relative path cocycle to homology. [Naturality](../PeriodPathHomology/Naturality.lean)
identifies the resulting pullback with the original Betti pullback.

[PeriodPathHomology/Generate](../PeriodPathHomology/Generate.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpathhomology)

</details>

<a name="periodpathintegral"></a>

<details>
<summary>Ordinary integrals of logarithmic forms on singular edges · <code>PeriodPathIntegral</code></summary>

[Lean source](../PeriodPathIntegral.lean) · [Supporting files](../PeriodPathIntegral/)

[Smooth](../PeriodPathIntegral/Smooth.lean) identifies the absolutely convergent integral of
`dF/F` over a continuous semialgebraic simplex of dimension one with
the endpoint difference of a continuous logarithm of its values.
The function `F` must be nonvanishing along the edge and have a
continuous differential there. [Affine](../PeriodPathIntegral/Affine.lean) gives the formula
for a coordinate minus a pole.

[PeriodPathIntegral/Exceptional](../PeriodPathIntegral/Exceptional.lean) · [PeriodPathIntegral/Velocity](../PeriodPathIntegral/Velocity.lean) · [PeriodPathIntegral/Formula](../PeriodPathIntegral/Formula.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpathintegral)

</details>

<a name="periodpunctureperiods"></a>

<details>
<summary>Winding about a finite set of poles · <code>PeriodPuncturePeriods</code></summary>

[Lean source](../PeriodPuncturePeriods.lean) · [Supporting files](../PeriodPuncturePeriods/)

[Theorem](../PeriodPuncturePeriods/Theorem.lean) proves that a closed period on the punctured
complex line with values in any abelian group admits a global
primitive exactly when it vanishes around each pole. One positively
oriented separating circle per pole suffices. [Values](../PeriodPuncturePeriods/Values.lean)
computes the logarithmic periods of these circles.

[PeriodPuncturePeriods/Bridge](../PeriodPuncturePeriods/Bridge.lean) · [PeriodPuncturePeriods/Gap](../PeriodPuncturePeriods/Gap.lean) · [PeriodPuncturePeriods/Primitive](../PeriodPuncturePeriods/Primitive.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpunctureperiods)

</details>

<a name="periodmarkedline"></a>

<details>
<summary>Integral periods of a marked punctured line · <code>PeriodMarkedLine</code></summary>

[Lean source](../PeriodMarkedLine.lean) · [Supporting files](../PeriodMarkedLine/)

Let the finite poles be `a i` and the marks `b 0, …, b m`. All are
distinct. Infinity is also removed. [Paths](../PeriodMarkedLine/Paths.lean) allows any
choices of one positively oriented separating circle per finite pole
and one path from the initial mark to each remaining mark.
[Basis](../PeriodMarkedLine/Basis.lean) proves these classes form a basis of actual
relative singular homology over both ℤ and ℂ, respected by the
coefficient map. [Lattice](../PeriodMarkedLine/Lattice.lean) recovers the precise
integral cohomology lattice by evaluation on that basis.

[PeriodMarkedLine/Forms](../PeriodMarkedLine/Forms.lean) · [PeriodMarkedLine/Matrix](../PeriodMarkedLine/Matrix.lean) · [PeriodMarkedLine/Normalized](../PeriodMarkedLine/Normalized.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodmarkedline)

</details>

<a name="periodmarkedmotion"></a>

<details>
<summary>Transport for moving marked lines · <code>PeriodMarkedMotion</code></summary>

[Lean source](../PeriodMarkedMotion.lean) · [Supporting files](../PeriodMarkedMotion/)

[Theorem.lean](../PeriodMarkedMotion/Theorem.lean) gives the grouped target `SharpPeriods.MarkedMotion.verified`. The base is any topological space. All finite poles and marks are ordered, continuous and distinct at every fiber. Infinity is also removed.

[PeriodMarkedMotion/Product](../PeriodMarkedMotion/Product.lean) · [PeriodMarkedMotion/Class](../PeriodMarkedMotion/Class.lean) · [PeriodMarkedMotion/Path](../PeriodMarkedMotion/Path.lean) · [PeriodMarkedMotion/Logs](../PeriodMarkedMotion/Logs.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodmarkedmotion)

</details>

<a name="periodmarkedscheme"></a>

<details>
<summary>Scheme pairs of moving marked lines · <code>PeriodMarkedScheme</code></summary>

[Lean source](../PeriodMarkedScheme.lean) · [Supporting files](../PeriodMarkedScheme/)

The grouped target is [`SharpPeriods.MarkedScheme.verified`](../PeriodMarkedScheme/Theorem.lean). The input is a family of ordered marks and finite poles over a complex algebra. Differences of distinct sections are units.

[PeriodMarkedScheme/Boundary](../PeriodMarkedScheme/Boundary.lean) · [PeriodMarkedScheme/Joint](../PeriodMarkedScheme/Joint.lean) · [PeriodMarkedScheme/Pair](../PeriodMarkedScheme/Pair.lean) · [PeriodMarkedScheme/C2](../PeriodMarkedScheme/C2.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodmarkedscheme)

</details>

<a name="periodmarkedvariation"></a>

<details>
<summary>A geometric graded-polarizable mixed Tate system · <code>PeriodMarkedVariation</code></summary>

[Lean source](../PeriodMarkedVariation.lean) · [Supporting files](../PeriodMarkedVariation/)

The grouped target is [`SharpPeriods.MarkedVariation.verified`](../PeriodMarkedVariation/Theorem.lean). The base is a smooth complex affine scheme, the fibers are punctured affine lines relative to a nonempty finite set of marks, and the labeled sections have invertible pairwise differences.

[PeriodMarkedVariation/Intrinsic](../PeriodMarkedVariation/Intrinsic.lean) · [PeriodMarkedVariation/Integration](../PeriodMarkedVariation/Integration.lean) · [PeriodMarkedVariation/System](../PeriodMarkedVariation/System.lean) · [PeriodMarkedVariation/Arithmetic](../PeriodMarkedVariation/Arithmetic.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodmarkedvariation)

</details>

<a name="periodmarkeddisc"></a>

<details>
<summary>Limit of the logarithmic Hodge step · <code>PeriodMarkedDisc</code></summary>

[Lean source](../PeriodMarkedDisc.lean) · [Supporting files](../PeriodMarkedDisc/)

The grouped target is [`SharpPeriods.MarkedDisc.verified`](../PeriodMarkedDisc/Theorem.lean). Write each marked ratio as $z^a\exp h(z)$ on a small disc. [Euler.lean](../PeriodMarkedDisc/Euler.lean) identifies the holomorphic Euler logarithmic derivative with the fraction-field expression and its residue with the integer $a$.

[PeriodMarkedDisc/Monodromy](../PeriodMarkedDisc/Monodromy.lean) · [PeriodMarkedDisc/Limit](../PeriodMarkedDisc/Limit.lean) · [PeriodMarkedDisc/Canonical](../PeriodMarkedDisc/Canonical.lean) · [PeriodMarkedDisc/Kummer](../PeriodMarkedDisc/Kummer.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodmarkeddisc)

</details>

<a name="periodmarkedlimit"></a>

<details>
<summary>Limiting mixed Hodge structures for a moving marked line · <code>PeriodMarkedLimit</code></summary>

[Lean source](../PeriodMarkedLimit.lean) · [Supporting files](../PeriodMarkedLimit/)

[The checked result](../PeriodMarkedLimit/Theorem.lean) applies to every meromorphic punctured disc in the base of the scheme pair. On sufficiently small discs, each marked ratio is a power of the parameter times a nonvanishing holomorphic factor. In a reference Betti stalk, removing the actual monodromy gives a holomorphic family of Hodge graphs. Its value at zero gives a mixed Hodge structure. The relative weight filtration equals the original weight filtration. The monodromy logarithm lowers weights by two and Hodge indices by one.

[PeriodMarkedLimit/Structure](../PeriodMarkedLimit/Structure.lean) · [PeriodMarkedLimit/Leading](../PeriodMarkedLimit/Leading.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodmarkedlimit)

</details>

<a name="periodmarkedweights"></a>

<details>
<summary>Monodromy weights of the marked-line variation · <code>PeriodMarkedWeights</code></summary>

[Lean source](../PeriodMarkedWeights.lean) · [Supporting files](../PeriodMarkedWeights/)

The grouped target is [`SharpPeriods.MarkedWeights.verified`](../PeriodMarkedWeights/Theorem.lean). The middle weight step is the span of the integral classes from the marked points. Every graph obtained by a logarithmic correction of the forms complements this step, and its coefficients are unique. The uncorrected step is the span of the logarithmic classes.

[PeriodMarkedWeights/Operator](../PeriodMarkedWeights/Operator.lean) · [PeriodMarkedWeights/Relative](../PeriodMarkedWeights/Relative.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodmarkedweights)

</details>

<a name="periodmarkedlattice"></a>

<details>
<summary>Canonical lattice and the two boundary conditions for a logarithmic frame · <code>PeriodMarkedLattice</code></summary>

[Lean source](../PeriodMarkedLattice.lean) · [Supporting files](../PeriodMarkedLattice/)

[Theorem.lean](../PeriodMarkedLattice/Theorem.lean) assembles `SharpPeriods.MarkedLattice.verified`. [Strict.lean](../PeriodMarkedLattice/Strict.lean) gives a general sufficient condition for freeness of the two successive graded quotients. A logarithmic basis with nilpotent residue must be adapted to both flags. Its coordinate projections are only required to preserve the lattice and Hodge steps. They need not be horizontal.

[PeriodMarkedLattice/Geometric](../PeriodMarkedLattice/Geometric.lean) · [PeriodMarkedLattice/Euler](../PeriodMarkedLattice/Euler.lean) · [PeriodMarkedLattice/Comparison](../PeriodMarkedLattice/Comparison.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodmarkedlattice)

</details>

<a name="periodmarkedadmissibility"></a>

<details>
<summary>A geometric family with canonical admissible mixed filtrations · <code>PeriodMarkedAdmissibility</code></summary>

[Lean source](../PeriodMarkedAdmissibility.lean) · [Supporting files](../PeriodMarkedAdmissibility/)

[The theorem](../PeriodMarkedAdmissibility/Theorem.lean) starts with labeled poles and a nonempty set of labeled marks, all disjoint sections of the affine line over any smooth complex affine base. Infinity is punctured. In relative degree one it constructs the graded-polarizable variation by integration, realizes both flags uniquely as subsheaves of the canonical regular left module, and proves the two boundary conditions on every meromorphic arc. The results hold for every regular realization and shift. Disjointness is required only on the base. The sections may coalesce or escape to infinity at the boundary.

[PeriodMarkedAdmissibility/Frame](../PeriodMarkedAdmissibility/Frame.lean) · [PeriodMarkedAdmissibility/Steps](../PeriodMarkedAdmissibility/Steps.lean) · [PeriodMarkedAdmissibility/Variation](../PeriodMarkedAdmissibility/Variation.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodmarkedadmissibility)

</details>

## Moving marks on projective curves

On a fixed projective curve, [endpoint integrals](#periodcompacthodge) control degree one even when marks meet in the limit. For a family, check whether [base change makes the ambient curves constant](#periodisotrivialcurves). A different [criterion using fiberwise symmetries](#periodsymmetricfamilies) applies to some varying curves.

<a name="periodintrinsicfibers"></a>

<details>
<summary>Intrinsic structures on a finite marked pure fiber · <code>PeriodIntrinsicFibers</code></summary>

[Lean source](../PeriodIntrinsicFibers.lean) · [Supporting files](../PeriodIntrinsicFibers/)

[Theorem](../PeriodIntrinsicFibers/Theorem.lean) collects functoriality, uniqueness, the product case and descent. A [chart](../PeriodIntrinsicFibers/Chart.lean) consists of an algebraic isomorphism to an ambient scheme with pure absolute cohomology and a finite marking on complex points. The relative mixed structure comes from the filtered cone of restriction. [Naturality](../PeriodIntrinsicFibers/Natural.lean) for any algebraic map of marked spaces implies independence of the chart and [compatibility](../PeriodIntrinsicFibers/Change.lean) with the Betti base-change maps.

[PeriodIntrinsicFibers/Graphs](../PeriodIntrinsicFibers/Graphs.lean) · [PeriodIntrinsicFibers/Surjection](../PeriodIntrinsicFibers/Surjection.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodintrinsicfibers)

</details>

<a name="periodgraphproduct"></a>

<details>
<summary>Stability for a product with moving graphs · <code>PeriodGraphProduct</code></summary>

[Lean source](../PeriodGraphProduct.lean) · [Supporting files](../PeriodGraphProduct/)

`SharpPeriods.GraphProduct.verified` proves integral invariance in every degree for a family topologically identified with a product whose marks are finitely many disjoint continuous sections into a Hausdorff space. In a pullback over a contractible parameter space the ambient space and the union of the graphs each have product coordinates. Applying the integral relative homology sequence proves the fiber inclusion is an equivalence in all degrees. This supplies the stability and fiber identifications needed for the comparison in `CompactHodge`.

</details>

<a name="periodcompactmotion"></a>

<details>
<summary>Transport with moving points · <code>PeriodCompactMotion</code></summary>

[Lean source](../PeriodCompactMotion.lean) · [Supporting files](../PeriodCompactMotion/)

`SharpPeriods.CompactMotion.verified` computes degree-one transport in a stable topological family mapping to a fixed Hausdorff space with continuously varying distinct labelled points. It identifies the kernel of forgetting a finite marking with endpoint coboundaries. These coboundaries travel horizontally. For a fixed closed singular cocycle, the difference between its new relative class and transport of its old class is exactly the coboundary of its integrals along the marked paths.

The proof uses a cocycle on the path family corrected by a primitive on each marked path. The result includes the empty marking.

</details>

<a name="periodproperprimitives"></a>

<details>
<summary>Extension of marked paths · <code>PeriodProperPrimitives</code></summary>

[Lean source](../PeriodProperPrimitives.lean) · [Supporting files](../PeriodProperPrimitives/)

`SharpPeriods.ProperPrimitives.verified` finds simultaneous analytic potentials for any finite collection of morphisms from a smooth complex scheme to a smooth universally closed complex scheme, given an analytic degree-one cocycle on the target. Their pullbacks are analytic on interior probes and extend to the origin of every meromorphic disc in the source. The points may coincide at the origin.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodproperprimitives)

</details>

<a name="periodcompactrows"></a>

<details>
<summary>Regular columns and boundary values · <code>PeriodCompactRows</code></summary>

[Lean source](../PeriodCompactRows.lean) · [Supporting files](../PeriodCompactRows/)

`SharpPeriods.CompactRows.verified` treats a stable family of pairs mapping to a fixed smooth proper space with moving algebraic labels. It proves that each endpoint column and each relative lift of a closed analytic degree-one cocycle is an algebraic section in every regular realization. The proof applies to smooth universally closed targets with Hausdorff analytification.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodcompactrows)

</details>

<a name="periodcompactlimits"></a>

<details>
<summary>Both tests for variations generated by moving endpoint integrals · <code>PeriodCompactLimits</code></summary>

[Lean source](../PeriodCompactLimits.lean) · [Supporting files](../PeriodCompactLimits/)

`SharpPeriods.CompactLimits.verified` treats effective mixed structures of weights zero and one on the actual local systems of any stable pair. Weight zero must be the space of horizontal endpoint columns. The first Hodge step must be generated by finitely many regular sections extending in horizontal coordinates on discs, constant there modulo the endpoint space.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodcompactlimits)

</details>

<a name="periodcompacthodge"></a>

<details>
<summary>The intrinsic first Hodge step and moving marks · <code>PeriodCompactHodge</code></summary>

[Lean source](../PeriodCompactHodge.lean) · [Supporting files](../PeriodCompactHodge/)

`SharpPeriods.CompactHodge.verified` constructs the degree-one variation on an actual stable pair mapping to a fixed smooth integral projective curve of arbitrary genus with any finite number of distinct moving algebraic marks. The comparison need only induce an isomorphism on relative integral homology in degree one. The theorem imposes no hypothesis on the Hodge numbers, polarizations or boundary tests. It also applies in arbitrary dimension when the fixed ambient scheme has the ordinary pure comparison, compact analytification, universal closedness and an absolute degree-one polarization.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodcompacthodge)

</details>

<a name="periodprojectivemotion"></a>

<details>
<summary>A fixed projective curve with moving algebraic points · <code>PeriodProjectiveMotion</code></summary>

[Lean source](../PeriodProjectiveMotion.lean) · [Supporting files](../PeriodProjectiveMotion/)

`SharpPeriods.ProjectiveMotion.verified` constructs the degree-wise regular mixed comparison and proves both boundary tests for the product of a smooth quasi-compact complex base with any smooth integral projective curve. The relative part is the closed union of the graphs of any finite list of morphisms from the base to the curve, pointwise distinct on the base. It also works for every closed subscheme with that same complex locus, including thickenings. The empty list gives absolute cohomology.

[periodcompacthodge](#periodcompacthodge) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodprojectivemotion)

</details>

<a name="periodorderedmarks"></a>

<details>
<summary>Ordering the sheets of a finite étale scheme · <code>PeriodOrderedMarks</code></summary>

[Lean source](../PeriodOrderedMarks.lean) · [Supporting files](../PeriodOrderedMarks/)

For a finite étale morphism over a complex scheme locally of finite type, [Theorem](../PeriodOrderedMarks/Theorem.lean) constructs a family of finite étale maps covering every scheme point. Each carries precisely the labelled lifts of every complex point of the marking. A constant fiber size gives one surjective finite étale map.

[PeriodOrderedMarks/Tuple](../PeriodOrderedMarks/Tuple.lean) · [PeriodOrderedMarks/Sections](../PeriodOrderedMarks/Sections.lean) · [PeriodOrderedMarks/Values](../PeriodOrderedMarks/Values.lean) · [PeriodOrderedMarks/Cover](../PeriodOrderedMarks/Cover.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodorderedmarks)

</details>

<a name="periodisotrivialcurves"></a>

<details>
<summary>Isotrivial projective curve families with finite étale markings · <code>PeriodIsotrivialCurves</code></summary>

[Lean source](../PeriodIsotrivialCurves.lean) · [Supporting files](../PeriodIsotrivialCurves/)

[Theorem](../PeriodIsotrivialCurves/Theorem.lean) proves three geometric boundary comparisons. A stable product with a smooth integral projective complex curve and a finite étale marking of constant fiber size has the intrinsic admissible variation over the whole smooth base. There is no choice of labels. A smooth separated family of curves that is locally a product on jointly surjective smooth quasi-compact base changes has both tests on simultaneous algebraic strata through any specified degree. The ambient curves can differ between charts.

[PeriodIsotrivialCurves/Dense](../PeriodIsotrivialCurves/Dense.lean) · [PeriodIsotrivialCurves/Local](../PeriodIsotrivialCurves/Local.lean) · [PeriodIsotrivialCurves/Fiber](../PeriodIsotrivialCurves/Fiber.lean) · [PeriodIsotrivialCurves/Stratum](../PeriodIsotrivialCurves/Stratum.lean) · [periodorderedmarks](#periodorderedmarks) · [periodintrinsicfibers](#periodintrinsicfibers) · [periodprojectivemotion](#periodprojectivemotion) · [hodge](hodge.md#periodsaitodescent) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodisotrivialcurves)

</details>

<a name="periodsymmetricfamilies"></a>

<details>
<summary>Varying projective curves with independent fiberwise symmetries · <code>PeriodSymmetricFamilies</code></summary>

[Lean source](../PeriodSymmetricFamilies.lean) · [Supporting files](../PeriodSymmetricFamilies/)

[Theorem](../PeriodSymmetricFamilies/Theorem.lean) constructs the graded-polarized variation and proves both boundary tests on a finite simultaneous partition through any given degree. The base is affine of finite type over ℂ. The separated family is smooth of relative dimension one with integral projective fibers, and the marked complex set in each fiber is finite.

[PeriodSymmetricFamilies/Partition](../PeriodSymmetricFamilies/Partition.lean) · [PeriodSymmetricFamilies/Transplant](../PeriodSymmetricFamilies/Transplant.lean) · [hodge](hodge.md#periodsplitsymmetry) · [hodge](hodge.md#periodsaitosplit) · [deligne](deligne.md#perioddelignereducedsystems) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodsymmetricfamilies)

</details>

## Moving punctures and the dual variation

With no relative marks on the open curve, the [pairing with the marked compact curve](#periodpurefamilies) is flat under the stated comparison hypotheses. Equations from the compact Hodge step define an [algebraic kernel](#periodpuredualkernel) on the open family. For distinct punctures moving on a fixed projective curve, this leads to [admissibility in degree one](#periodpureopenvariation).

<a name="periodpuremoving"></a>

<details>
<summary>Local motion of distinct points · <code>PeriodPureMoving</code></summary>

[Lean source](../PeriodPureMoving.lean) · [Supporting files](../PeriodPureMoving/)

`SharpPeriods.PureMoving.verified` treats a finite family of continuous, distinct points on a compact Hausdorff surface with a complex atlas. Every path in a sufficiently small neighborhood of its initial parameter admits a continuous family of maps of the surface, initially the identity. The preimage of each initial mark is exactly the corresponding moving point.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpuremoving)

</details>

<a name="periodpureisotopy"></a>

<details>
<summary>Local simultaneous motion by homeomorphisms · <code>PeriodPureIsotopy</code></summary>

[Lean source](../PeriodPureIsotopy.lean) · [Supporting files](../PeriodPureIsotopy/)

`SharpPeriods.PureIsotopy.verified` strengthens the local motion result. A finite family of continuous points on a compact Hausdorff surface with a complex atlas, distinct at a chosen parameter, admits nearby ambient homeomorphisms carrying all initial labels to their new locations. Both directions are jointly continuous. At the initial parameter the homeomorphism is the identity.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpureisotopy)

</details>

<a name="periodpurelinkmotion"></a>

<details>
<summary>Transport of the relative cup pairing · <code>PeriodPureLinkMotion</code></summary>

[Lean source](../PeriodPureLinkMotion.lean) · [Supporting files](../PeriodPureLinkMotion/)

`SharpPeriods.PureLinkMotion.verified` gives a topological criterion for transporting the pairing with the open complement through a cylinder.

`Primitives` normalizes local singular primitives at points of the marking. If the marking and the ambient space have local path bases there, the normalized functions vanish on the marking and agree as germs on overlaps.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpurelinkmotion)

</details>

<a name="periodpuretravel"></a>

<details>
<summary>The cup product under path transport · <code>PeriodPureTravel</code></summary>

[Lean source](../PeriodPureTravel.lean) · [Supporting files](../PeriodPureTravel/)

`SharpPeriods.PureTravel.verified` proves invariance under the actual singular Betti transport on two stable families. The first family maps to a fixed compact surface with finite distinct moving marks. The second has empty relative part and maps to the surface avoiding those marks. The two resulting pullbacks are required to be surjective. Any function computed by the link cup followed by a fixed evaluation is then invariant.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpuretravel)

</details>

<a name="periodpurefamilies"></a>

<details>
<summary>Cohomology of a moving open curve and its marked compactification · <code>PeriodPureFamilies</code></summary>

[Lean source](../PeriodPureFamilies.lean) · [Supporting files](../PeriodPureFamilies/)

`SharpPeriods.PureFamilies.verified` identifies the degree-one singular cohomology of an algebraic family of open curves with the complex dual of its marked compact companion. The pairing is integral-valued on the two cohomology lattices and flat for every path. The open Hodge step at p annihilates exactly the compact step at 2 − p. The open weight step at p annihilates exactly the compact step at 1 − p.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpurefamilies)

</details>

<a name="periodpuredualrows"></a>

<details>
<summary>The compact periods as equations on the open family · <code>PeriodPureDualRows</code></summary>

[Lean source](../PeriodPureDualRows.lean) · [Supporting files](../PeriodPureDualRows/)

`SharpPeriods.PureDualRows.verified` treats a flat duality with a marked period model whose Hodge generators follow local primitive corrections along algebraic moving labels. The labels take values in a smooth universally closed variety. Every regular realization of the companion then has trivial deck transformation along the tested discs. The equations given by pairing with the compact Hodge columns have regular algebraic coordinates on every chart.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpuredualrows)

</details>

<a name="periodpuredualkernel"></a>

<details>
<summary>Algebraicity of the dual Hodge filtration · <code>PeriodPureDualKernel</code></summary>

[Lean source](../PeriodPureDualKernel.lean) · [Supporting files](../PeriodPureDualKernel/)

The first Hodge step on the open companion is the common kernel of equations obtained by pairing against the marked Hodge basis. `SharpPeriods.PureDualKernel.verified` proves that this kernel is an algebraic subbundle in every regular realization of the open family.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpuredualkernel)

</details>

<a name="periodpuredualflags"></a>

<details>
<summary>The ordinary mixed variation on the open companion · <code>PeriodPureDualFlags</code></summary>

[Lean source](../PeriodPureDualFlags.lean) · [Supporting files](../PeriodPureDualFlags/)

`SharpPeriods.PureDualFlags.verified` derives the ordinary variation criterion from a dual marked period model. It gives parallel weights, algebraicity and transversality of the Hodge filtration, and algebraicity of every joint filtration step. The weight interval runs from one to two. Opposedness in weight two implies that the first Hodge step projects onto the entire weight-two quotient.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpuredualflags)

</details>

<a name="periodpureconstantgrades"></a>

<details>
<summary>Polarizing constant weight grades · <code>PeriodPureConstantGrades</code></summary>

[Lean source](../PeriodPureConstantGrades.lean) · [Supporting files](../PeriodPureConstantGrades/)

`SharpPeriods.PureConstantGrades.verified` applies to an ordinary effective geometric variation over any smooth base. The weight interval may extend beyond the cohomological degree. The inputs are fiberwise polarizability, trivial loop action on each grade and pathwise preservation of each graded Hodge step.

`Travel` derives path independence on the graded quotients. The [main module](../PeriodPureConstantGrades.lean) transports one integral polarization per path component to obtain a parallel system and realizes the variation with that choice. The treatment uses the ordinary variation criterion in [`PeriodSaitoPolarizations`](hodge.md#periodsaitopolarizations).

</details>

<a name="periodpuredualboundary"></a>

<details>
<summary>Admissibility for a dual marked period model · <code>PeriodPureDualBoundary</code></summary>

[Lean source](../PeriodPureDualBoundary.lean) · [Supporting files](../PeriodPureDualBoundary/)

`SharpPeriods.PureDualBoundary.verified` proves both disc tests in every accepted regular realization of the companion. It returns the ordinary comparison, triviality of the deck transformation, vanishing of the normalized residue after ramification, stability of intersection ranks and admissibility for each realized interval.

[periodpureopenvariation](#periodpureopenvariation) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpuredualboundary)

</details>

<a name="periodpureopenvariation"></a>

<details>
<summary>Admissibility for moving punctures on a fixed curve · <code>PeriodPureOpenVariation</code></summary>

[Lean source](../PeriodPureOpenVariation.lean) · [Supporting files](../PeriodPureOpenVariation/)

`SharpPeriods.PureOpenVariation.verified` proves admissibility in degree one for any genus and any finite number of distinct algebraic moving punctures on a fixed integral smooth projective curve. The labels may come together at points outside the base. The relative marking of the open fiber is empty.

[periodpurefamilies](#periodpurefamilies) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpureopenvariation)

</details>

## Graph complements and relative marks

Begin with [disjoint moving graphs](#periodpuregraphcurves) in a product with a projective curve. [Stratification](#periodpureunorderedstrata) allows the number of punctures to change. When both punctures and marks move, the [compact comparison](#periodpurepairs) controls weights through one. Check the bounds on the two point counts before applying it to all of relative degree one.

<a name="periodpuregraphbundle"></a>

<details>
<summary>Stability for graph complements · <code>PeriodPureGraphBundle</code></summary>

[Lean source](../PeriodPureGraphBundle.lean) · [Supporting files](../PeriodPureGraphBundle/)

`SharpPeriods.PureGraphBundle.verified` proves local topological triviality and Betti stability over any parameter space. The ambient space is homeomorphic over the base to the complement of selected graphs of continuous distinct labels on a fixed compact Hausdorff surface with a complex atlas. Another selection of those labels determines the relative marking.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpuregraphbundle)

</details>

<a name="periodpuregraphcurves"></a>

<details>
<summary>The actual family obtained by removing moving graphs · <code>PeriodPureGraphCurves</code></summary>

[Lean source](../PeriodPureGraphCurves.lean) · [Supporting files](../PeriodPureGraphCurves/)

`SharpPeriods.PureGraphCurves.verified` takes a smooth quasi-compact complex base, one integral smooth projective curve of arbitrary genus and finitely many algebraic maps from the base to the curve. Their values are distinct at each complex point of the base. The theorem constructs the complement of their closed graphs in the product and proves admissibility of its intrinsic singular cohomology in every degree. It also applies to any open immersion with this same image on complex points.

[periodpureopenvariation](#periodpureopenvariation) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpuregraphcurves)

</details>

<a name="periodpuregraphdescent"></a>

<details>
<summary>Descent for open curves · <code>PeriodPureGraphDescent</code></summary>

[Lean source](../PeriodPureGraphDescent.lean) · [Supporting files](../PeriodPureGraphDescent/)

`SharpPeriods.PureGraphDescent.verified` works with stable Betti pairs over smooth bases. `Models` chooses a smooth projective compactification of each open curve and records finiteness of its relative marks. The resulting Hodge and weight flags are independent of these choices. `compatible` compares them under the actual canonical isomorphism on Betti cohomology after base change.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpuregraphdescent)

</details>

<a name="periodpureunordered"></a>

<details>
<summary>Curves with unordered moving punctures · <code>PeriodPureUnordered</code></summary>

[Lean source](../PeriodPureUnordered.lean) · [Supporting files](../PeriodPureUnordered/)

`SharpPeriods.PureUnordered.verified` treats a smooth quasi-compact base and a family that becomes a product with a smooth integral projective curve after a proper étale surjection. A closed subscheme finite étale over the base specifies the punctures. Their number must be constant. The `connected` field proves this automatically for a preconnected base.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpureunordered)

</details>

<a name="periodpureunorderedstrata"></a>

<details>
<summary>Stratifying arbitrary families of punctures · <code>PeriodPureUnorderedStrata</code></summary>

[Lean source](../PeriodPureUnorderedStrata.lean) · [Supporting files](../PeriodPureUnorderedStrata/)

`SharpPeriods.PureUnorderedStrata.verified.product` starts with any closed subscheme of the product of an affine complex base of finite type and a smooth proper integral complex curve. It constructs the open complement and proves that a single finite partition of the base into smooth algebraic strata works in all cohomological degrees. The removed locus can have multiplicities, collisions, ramification and whole fibers. The `any` field extends this to separated smooth curve families trivialized by a proper étale surjection, given an open immersion with the complementary image on complex points.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpureunorderedstrata)

</details>

<a name="periodpureinclusions"></a>

<details>
<summary>Relative labels over a smooth base · <code>PeriodPureInclusions</code></summary>

[Lean source](../PeriodPureInclusions.lean) · [Supporting files](../PeriodPureInclusions/)

`SharpPeriods.PureInclusions.verified.relative` treats a stable relative pair whose absolute family satisfies `PureUnordered.Ready`. The marking must be finite on all fibers. In degree one it can have at most one point. The resulting admissibility holds over the original smooth base, without passing to strata. The `flat` comparison comes from the actual inclusion of the empty boundary, and the Hodge and weight flags are those of any smooth compactification.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpureinclusions)

</details>

<a name="periodpurepointed"></a>

<details>
<summary>Relative points in a family of punctured curves · <code>PeriodPurePointed</code></summary>

[Lean source](../PeriodPurePointed.lean) · [Supporting files](../PeriodPurePointed/)

`SharpPeriods.PurePointed.verified.curve` gives one smooth stratification for both the open and relative family. The hypotheses on the ambient curve and the moving punctures are those of [`PeriodPureUnorderedStrata`](#periodpureunorderedstrata). The relative marking is a closed immersion into the open family. In each fiber its complex points must be empty, a singleton, or the whole open fiber. `one` verifies this condition if the composite to the base is injective on complex points, as for a section.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpurepointed)

</details>

<a name="periodpurepairs"></a>

<details>
<summary>The compact contribution to relative cohomology of moving open curves · <code>PeriodPurePairs</code></summary>

[Lean source](../PeriodPurePairs.lean) · [Supporting files](../PeriodPurePairs/)

`SharpPeriods.PurePairs.verified` uses disjoint lists of ordered moving punctures and relative points in a fixed smooth integral projective curve over a smooth quasi-compact base. It applies to the open graph complement, including the explicit scheme in [`PeriodPureInclusions`](#periodpureinclusions).

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpurepairs)

</details>

<a name="periodpurelocalcurves"></a>

<details>
<summary>Locally isotrivial punctured families · <code>PeriodPureLocalCurves</code></summary>

[Lean source](../PeriodPureLocalCurves.lean) · [Supporting files](../PeriodPureLocalCurves/)

`SharpPeriods.PureLocalCurves.verified` removes the need for a single proper étale trivializing cover of the base in the stratified theorems. It applies over affine complex bases of finite type. For each scheme point of the base, a quasi-compact smooth base change whose image contains the point must make the ambient family a product with a smooth integral projective curve. The ambient family is separated and smooth of relative dimension one.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodpurelocalcurves)

</details>

## Testing higher-dimensional pairs on curves

A single [reduced closed subscheme of dimension at most one](#periodcurvedetection) detects relative degree one. The [numerical criterion](#periodcurvepullbacks) is an additional requirement for a compatible mixed structure. General vanishing of the dimension defect is open in this development. [Generation modulo weight zero](#periodcurveweights) proves vanishing for products under the stated hypotheses.

<a name="periodcurvealgebraicity"></a>

<details>
<summary>Algebraic dimension of a semialgebraic path · <code>PeriodCurveAlgebraicity</code></summary>

[Lean source](../PeriodCurveAlgebraicity.lean) · [Supporting files](../PeriodCurveAlgebraicity/)

For any polynomial presentation of a complex affine scheme and any tame
singular one-simplex, take the kernel of restriction of regular functions
to the simplex. Every prime containing this ideal has residue domain of
transcendence degree at most one.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodcurvealgebraicity)

</details>

<a name="periodcurveclosures"></a>

<details>
<summary>Closed curve supports in a separated scheme · <code>PeriodCurveClosures</code></summary>

[Lean source](../PeriodCurveClosures.lean) · [Supporting files](../PeriodCurveClosures/)

`verified` puts the image of a semialgebraic simplex of dimension one
under an arbitrary affine-source morphism in a reduced closed subscheme
of dimension at most one. This includes passage from individual affine
charts to the ambient complex scheme. Restriction gives finitely many
minimal primes. Dominance induces an embedding of complex function
fields, so the closures of the images of the resulting integral schemes
have dimension at most one. This bound survives finite unions.

</details>

<a name="periodcurvedetection"></a>

<details>
<summary>One closed curve detects all of relative degree one · <code>PeriodCurveDetection</code></summary>

[Lean source](../PeriodCurveDetection.lean) · [Supporting files](../PeriodCurveDetection/)

For every separated complex scheme of finite type with any algebraic
closed marking, one reduced closed subscheme of dimension at most one
with the pulled back marking suffices to detect every class in relative
Betti cohomology of degree one. No smoothness, projectivity or dimension
hypothesis on the ambient pair is needed.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodcurvedetection)

</details>

<a name="periodcurvecomparisons"></a>

<details>
<summary>Determining both filtrations by algebraic maps · <code>PeriodCurveComparisons</code></summary>

[Lean source](../PeriodCurveComparisons.lean) · [Supporting files](../PeriodCurveComparisons/)

`curve k` is the intrinsic mixed theory of closed pairs of separated complex
schemes of finite type and dimension at most one. `extend` constructs a
functorial effective and graded-polarizable mixed structure in degree `k`
on any closed pair detected and generated by regular pullbacks from this
theory. It recovers the original structures and agrees with any functorial
extension. Only the action on ordinary Betti cohomology enters the two
hypotheses. Finite subsets suffice even when all regular maps are tested.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodcurvecomparisons)

</details>

<a name="periodcurvepullbacks"></a>

<details>
<summary>Intrinsic filtrations on relative H¹ of every closed complex scheme pair · <code>PeriodCurvePullbacks</code></summary>

[Lean source](../PeriodCurvePullbacks.lean) · [Supporting files](../PeriodCurvePullbacks/)

`W` and `F` are defined for every separated finite type complex
scheme with any closed marking. They are the intersections of the
inverse images of the corresponding filtrations under pullbacks to
all schemes of dimension at most one. Such maps are regular maps
of marked schemes. Both flags are bounded and functorial, and the
weight steps are rational. A single reduced closed subscheme
of dimension at most one computes **every** step of both flags.
The restriction map to it is injective.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodcurvepullbacks)

</details>

<a name="periodcurveweights"></a>

<details>
<summary>Relative and absolute weight steps · <code>PeriodCurveWeights</code></summary>

[Lean source](../PeriodCurveWeights.lean) · [Supporting files](../PeriodCurveWeights/)

For any separated complex scheme of finite type with a closed marking,
all nonnegative steps of the intrinsic weight filtration on relative H¹
are the inverse images of the absolute steps. In particular the kernel
of forgetting the marking has weight zero. Generation modulo this
weight by known mixed structures suffices for the numerical equality in
[CurvePullbacks](#periodcurvepullbacks). This includes every pair with
vanishing absolute H¹.

[periodcurveproducts](#periodcurveproducts) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodcurveweights)

</details>

<a name="periodcurveproducts"></a>

<details>
<summary>Relative degree one on products · <code>PeriodCurveProducts</code></summary>

[Lean source](../PeriodCurveProducts.lean) · [Supporting files](../PeriodCurveProducts/)

For two path-connected spaces, take the product of their markings. They
may both be empty. For nonempty markings, assume one is path connected.
The two projections and slices split relative singular homology in
degree one over any commutative ring. The proof uses rectangle and
diagonal identities for cocycles on paths.

[periodcurvepullbacks](#periodcurvepullbacks) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodcurveproducts)

</details>

<a name="periodcurvevariation"></a>

<details>
<summary>Relative degree one over a smooth base · <code>PeriodCurveVariation</code></summary>

[Lean source](../PeriodCurveVariation.lean) · [Supporting files](../PeriodCurveVariation/)

The input is a stable geometric pair with separated projection. Its
fibers have the canonical flags of [CurvePullbacks](#periodcurvepullbacks).
The interval of possible weights is 0 through 2. The numerical equality
needed for a mixed structure holds on every curve pair.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodcurvevariation)

</details>

## Testing differential equations on curves

Here the object under test is an algebraic connection. The [curve criterion](#periodcurvetest) relates stable lattices and quasi-unipotent monodromy to definability of branches under the stated chart hypotheses. For inhomogeneous systems on a punctured line, see the [descent of matching solutions](#periodcurvecomparison) under global nilpotence.

<a name="periodcurvetest"></a>

<details>
<summary>Testing an algebraic connection on curves · <code>PeriodCurveTest</code></summary>

[Lean source](../PeriodCurveTest.lean) · [Supporting files](../PeriodCurveTest/)

The closed statement is `SharpPeriods.CurveTest.verified` in
[Theorem.lean](../PeriodCurveTest/Theorem.lean). It proves a criterion for the
definability of horizontal branches in the period language.
The input is a matrix one-form $`\sum_i Y_i\,du_i`$ over a finitely
generated complex algebra $K$.

[PeriodCurveTest/Trait](../PeriodCurveTest/Trait.lean) · [PeriodCurveTest/Arc](../PeriodCurveTest/Arc.lean) · [PeriodCurveTest/Equivalence](../PeriodCurveTest/Equivalence.lean) · [PeriodCurveTest/Monodromy](../PeriodCurveTest/Monodromy.lean) · [PeriodCurveTest/Normalization](../PeriodCurveTest/Normalization.lean) · [PeriodCurveTest/Uniformizer](../PeriodCurveTest/Uniformizer.lean) · [PeriodCurveTest/Local](../PeriodCurveTest/Local.lean) · [PeriodCurveTest/Path](../PeriodCurveTest/Path.lean) · [PeriodCurveTest/ArcPlace](../PeriodCurveTest/ArcPlace.lean) · [PeriodCurveTest/Graph](../PeriodCurveTest/Graph.lean) · [PeriodCurveTest/Projective](../PeriodCurveTest/Projective.lean) · [PeriodCurveTest/Axis](../PeriodCurveTest/Axis.lean) · [PeriodCurveTest/Lifts](../PeriodCurveTest/Lifts.lean) · [PeriodCurveTest/Presentation](../PeriodCurveTest/Presentation.lean) · [PeriodCurveTest/Restriction](../PeriodCurveTest/Restriction.lean) · [PeriodCurveTest/Change](../PeriodCurveTest/Change.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/curves.md#periodcurvetest)

</details>

<a name="periodcurvecomparison"></a>

<details>
<summary>Inhomogeneous equations on a punctured line · <code>PeriodCurveComparison</code></summary>

[Lean source](../PeriodCurveComparison.lean) · [Supporting files](../PeriodCurveComparison/)

On the two charts of a cut punctured complex line, solve a linear inhomogeneous system and read the differences on each component of the overlap. [Surjection](../PeriodCurveComparison/Surjection.lean) realizes arbitrary prescribed differences by rational right-hand sides. For a globally nilpotent system, matching solutions descend to a rational solution regular on the line.

[Theorem](../PeriodCurveComparison/Theorem.lean) collects the existence, rationality and descent statements under `CurveComparison.verified`.

</details>
