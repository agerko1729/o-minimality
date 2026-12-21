# Curve periods, polarizations and moving points

[Guides by topic](../README.md#guides-by-topic) · [Module index](modules.md) · [Proof of Theorem 1.1](../../../../docs/SharpPeriods.md)

On a [smooth integral projective curve](#periodpureintrinsic), degree-one periods carry a pure Hodge structure polarized by the cup product. [Removing points and marking others](#periodpurepunctured) introduces two possible contributions. Loops around punctures detect weight two. Differences of endpoint values give weight zero.

For a family, check whether the punctures move, whether the marks move and whether the compact curve itself varies. The admissibility theorems cover different combinations of these hypotheses. For applications to higher-dimensional pairs, the [criterion using pullbacks to curves](#periodcurvepullbacks) separates detection of classes from existence of a compatible mixed structure.

## Topics

Choose a topic, then expand a note for the hypotheses, results and Lean files.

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

* [Filtration](../PeriodPureForms/Filtration.lean) gives steps on cohomology, with $F^0$
  the whole space and $F^{k+1}=0$. The steps are submodules over the
  base ring. Pullback of the diagrams, including change of base, takes
  each step into the corresponding step.
* [Connection](../PeriodPureForms/Connection.lean) proves Griffiths transversality for
  the existing Gauss–Manin connection. In a submersive coordinate
  presentation each coordinate derivative takes $F^p$ into
  $F^{p-1}$. The proof lifts the filtered cocycle to absolute forms,
  takes its differential and removes one base differential.
* [Integration](../PeriodPureForms/Integration.lean) maps the filtration of the absolute
  forms to the complex dual of ordinary singular diagram homology.
  Integration and the resulting subspaces are independent of the
  affine algebra presentations of the nodes. Pullback preserves the
  steps. For smooth nodes integration is a filtered isomorphism.

The filtration here is the ordinary form filtration. For an open
variety a mixed Hodge filtration generally requires logarithmic forms
on a compactification. Local freeness of the filtered pieces, strictness
of the differential, opposition and polarizations require separate
arguments.

</details>

<a name="periodpuregraded"></a>

<details>
<summary>Graded cohomology of filtered complexes · <code>PeriodPureGraded</code></summary>

[Lean source](../PeriodPureGraded.lean) · [Supporting files](../PeriodPureGraded/)

The entry point is [`SharpPeriods.PureGraded.verified`](../PeriodPureGraded.lean).
The complex may be infinite dimensional. Strictness means that each homogeneous
boundary lying in a given filtration step has a primitive in that same step.

* [Cycles](../PeriodPureGraded/Cycles.lean) and [Boundaries](../PeriodPureGraded/Boundaries.lean) present the cohomology of a graded
  step by degree-`k` vectors closed modulo the next step and by their boundary relation.
* [Edge](../PeriodPureGraded/Edge.lean) constructs the canonical linear equivalence from the associated graded
  of cohomology to this first page. Its value on every filtered cycle is specified.
* [Row](../PeriodPureGraded/Row.lean) and [Comparison](../PeriodPureGraded/Comparison.lean) identify the first page for a diagram
  of ordinary Kähler complexes with horizontal cohomology in form degree `n`
  and diagram degree `k - n`. The comparison simply reads form degree `n` of a
  closed representative.
* [Dimensions](../PeriodPureGraded/Dimensions.lean) deduces finite dimensionality from finite dimensional
  rows and sums the dimensions of those rows in each total degree.

The comparison is canonical. The complement chosen for the dimension argument
does not enter it. Proving strictness for the diagram is a separate step.

</details>

<a name="periodpurecech"></a>

<details>
<summary>The intrinsic filtration on scheme periods · <code>PeriodPureCech</code></summary>

[Lean source](../PeriodPureCech.lean) · [Supporting files](../PeriodPureCech/)

The declaration `SharpPeriods.PureCech.verified` in [PeriodPureCech.lean](../PeriodPureCech.lean) ties the ordinary relative Kähler filtration to the actual completed Čech classes and the scheme period pairing.

* `Ordinary` and `Relative` use the zero-ideal comparison of [PeriodAlgebraicBundleOrdinary](../PeriodAlgebraicBundleOrdinary.lean). The two models agree on form truncation, filtered classes and differential strictness.
* `Covers` proves that the comparison for Hartshorne classes commutes with restriction to the intersection rings. Pulling the ordinary filtration back to these classes gives `intrinsic`. Membership in this submodule is preserved and reflected by all changes of affine cover.
* `Period` and `Invariance` describe the images on the dual of true singular homology. For a smooth pair they consist precisely of the integrals of intrinsic filtered classes. They are independent of every coordinate presentation and every cover admitting an affine union cover.
* `Point` and `Integration` prove that over Spec ℂ the actual integration map is a linear isomorphism. Its Betti filtration is bounded and a class belongs to a step precisely when its integral belongs to the corresponding step.

For a general base the Betti image here is obtained from the relative classes of the family. The assertion of perfect integration over a point applies to ordinary forms on the fiber itself. This construction does not assert purity for general smooth pairs or identify the ordinary filtration with Deligne's logarithmic filtration for open varieties.

</details>

<a name="periodpuresubcover"></a>

<details>
<summary>Change of Čech cover for the form filtration · <code>PeriodPureSubcover</code></summary>

[Lean source](../PeriodPureSubcover.lean) · [Supporting files](../PeriodPureSubcover/)

The declaration `SharpPeriods.PureSubcover.verified` in [PeriodPureSubcover.lean](../PeriodPureSubcover.lean) assembles the results.

For the completed Čech model of an algebraic pair, `flag A k p` is the image of degree-`k` cocycles whose terms of form degree less than `p` vanish. Strictness asks for a filtered primitive whenever a homogeneous boundary lies in that step. Restricting to a subcover gives a filtered cohomology isomorphism and preserves and reflects strictness. The hypothesis `Good` requires zero or unit completion ideals, an injective choice of retained opens, isomorphisms on the retained rings and the affine local covering condition. For affine regions of an actual scheme pair the rings have zero completion ideal. Restricting from the union of two covers gives the comparison in [`Schemes.lean`](../PeriodPureSubcover/Schemes.lean).

The proof uses horizontal acyclicity on the deleted intersections. It supplies a primitive in the same form degree, then eliminates successive rows in the total complex. The local constructions adapt the affine localization and Čech homotopy arguments from [Augment](../PeriodAffineDescent/Augment.lean), [Corners](../PeriodSubcover/Corners.lean) and [Rows](../PeriodLeray/Rows.lean). The restriction arguments work over an arbitrary complex base algebra. These assertions concern the independence of a filtration and of strictness. Additional Hodge theory is needed to prove strictness and opposition in general.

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

* [Cycles](../PeriodPureActions/Cycles.lean) computes pullback in each affine intersection
  of a filtered Kähler representative. [Integration](../PeriodPureActions/Integration.lean)
  proves that the representative integrates to the pulled-back Betti class.
* [Regular](../PeriodPureActions/Regular.lean) constructs compatible finite affine covers for
  any regular map. An empty open in the source allows the chosen opens
  to cover the entire target even when the map is not surjective.
* [Functorial](../PeriodPureActions/Functorial.lean) characterizes the underlying continuous
  map by its action after including both fibers into the ambient schemes.
  This proves independence of the covers and the functor laws.
* [Glue](../PeriodPureActions/Glue.lean) constructs the unique regular map given by two compatible
  affine formulas. [Charts](../PeriodPureActions/Charts.lean) reads its pullback on forms
  in the given coordinate rings.

Strictness of the pullback means that the image of a step equals the
intersection of the full image with the corresponding target step.
This is distinct from strictness of the de Rham differential.

</details>

<a name="periodpurefibers"></a>

<details>
<summary>Ordinary de Rham filtration of individual smooth fibers · <code>PeriodPureFibers</code></summary>

[Lean source](../PeriodPureFibers.lean) · [Supporting files](../PeriodPureFibers/)

The entry point is `SharpPeriods.PureFibers.verified` in [PeriodPureFibers.lean](../PeriodPureFibers.lean).

For a closed pair over a complex base, `flag p b x k` is defined by pulling the schemes back to the single complex point `x`, taking the ordinary Kähler filtration and integrating into the dual of the actual relative singular homology at `x`. The hypotheses allow smoothness to be imposed only on the given fiber of each member of the pair. The ambient fiber must be separated and quasi-compact. No input filtration, decomposition or complex comparison matrix is required.

* `Space` and `Fiber` prove that every affine presentation of the fiber computes the same filtration and that integration is a linear isomorphism. Strictness of the form differential is also independent of presentation.
* `Pull` proves preservation of the intrinsic filtration under compatible regular maps of covered pairs, including change of base.
* `Polarization` uses finite generation of integral relative homology to obtain the full lattice on actual fiber cohomology. Degree zero is always polarized of type (0,0).
* `Geometric` uses the integral local system and `MixedStrictness.starV` of the geometric pair. If the horizontal Čech cohomology of the form rows vanishes off the diagonal on one affine cover, every degree is strictly filtered, polarized and opposed on Betti cohomology.

The general result constructs a bounded canonical filtration. Positive-degree polarizability in this group requires the stated row-vanishing hypothesis. Arbitrary relative or open pairs can have mixed cohomology. The ordinary filtration on their Kähler complexes need not agree with the logarithmic filtration on a compactification.

</details>

<a name="periodpuretransfer"></a>

<details>
<summary>Real structures on the geometric fiber · <code>PeriodPureTransfer</code></summary>

[Lean source](../PeriodPureTransfer.lean) · [Supporting files](../PeriodPureTransfer/)

[`SharpPeriods.PureTransfer.verified`](../PeriodPureTransfer.lean)
proves that the comparison from the smooth fiber over the complex point
to the actual singular cohomology of the family at that point identifies
the integral lattices in both directions.

[Polarization](../PeriodPureTransfer/Polarization.lean) transports every summand and the bilinear
form across a complex isomorphism carrying one lattice onto the other.
Lattice conjugation commutes with this isomorphism. The theorem on
the period side uses the canonical comparison of the two singular pairs.

Consequently opposition on the scheme fiber gives opposition with
`MixedStrictness.starV` on the family cohomology. Strictness and integral
polarizability on the scheme fiber give the full geometric pure conclusion.

</details>

<a name="periodpuredegeneration"></a>

<details>
<summary>Strictness and purity for the ordinary form filtration · <code>PeriodPureDegeneration</code></summary>

[Lean source](../PeriodPureDegeneration.lean) · [Supporting files](../PeriodPureDegeneration/)

[`PureDegeneration.verified`](../PeriodPureDegeneration.lean)
gives a criterion for strictness of the differential in
[`PureForms.filtration`](#periodpureforms).
It also treats the case with diagonal Hodge numbers.

* [Lifting](../PeriodPureDegeneration/Lifting.lean) proves strictness if and only if every
  homogeneous cocycle modulo the next filtration step has a
  homogeneous closed lift with the same leading component.
  This is the first-page degeneration criterion in terms of cochains.
* [Rows](../PeriodPureDegeneration/Rows.lean) identifies vanishing of the cohomology of an
  associated graded with exactness of the horizontal row of forms.
  For an ordinary Čech cover the diagonal condition is the
  vanishing of $H^q(\Omega^p)$ for $p\ne q$. The vertical
  differential cannot contribute in the lowest remaining form degree.
* Under this vanishing condition the differential is strict, odd
  cohomology vanishes and the Hodge filtration in degree $2m$
  has only the jump at $m$. For a smooth diagram and a full integral
  lattice the actual integration pairing then gives opposed
  filtrations and an integral [polarization](../PeriodPureDegeneration/Polarization.lean).

For any such polarization, Lean recovers the $(p,k-p)$ summands as
$F^p\cap\overline{F^{k-p}}$. Conjugation is defined by the
lattice. The bilinear form is rational on its rational span.
In the diagonal case the proof can choose a positive form using a
lattice basis. There is no claim of a cup-product identification
or of parallelism in a family. The vanishing hypotheses are
additional restrictions on the diagram.

</details>

<a name="periodpurerank"></a>

<details>
<summary>Betti numbers and the first page of the Hodge spectral sequence · <code>PeriodPureRank</code></summary>

[Lean source](../PeriodPureRank.lean) · [Supporting files](../PeriodPureRank/)

`SharpPeriods.PureRank.verified` proves the inequality between the Betti number in each degree and the sum of the horizontal form cohomology dimensions in that degree. Simultaneous equality is equivalent to strictness of the total differential for the intrinsic Hodge filtration. The hypotheses require the horizontal cohomology groups to be finite dimensional. The comparison with scheme Betti numbers uses the established perfect integration for a smooth pair.

* `Edge` exhibits each graded piece in cohomology as a quotient of the subspace of first-page classes that lift to actual cocycles. Equality of finite dimensions therefore forces all such lifts.
* `Rows` identifies the first page with the horizontal cohomology of forms and sums the bounds. It proves that equality in a given degree forces lifting in that degree.
* The main module transfers the criterion to schemes and their complex Betti spaces.

No Hodge symmetry or degeneration is assumed in the inequality.

</details>

<a name="periodpurediamond"></a>

<details>
<summary>Degeneration and opposition from coherent cohomology · <code>PeriodPureDiamond</code></summary>

[Lean source](../PeriodPureDiamond.lean) · [Supporting files](../PeriodPureDiamond/)

`SharpPeriods.PureDiamond.verified` applies to a smooth pair with compact ambient complex points. Assume horizontal form cohomology vanishes off the diagonal except in total degree one. In degree one assume finiteness and that the function cohomology dimension is at most the holomorphic form cohomology dimension. The total differential is strict, the resulting Betti filtrations are opposed to their integral conjugates in every degree, and there are integral polarizations in all degrees other than one. For an absolute smooth curve, the usual four coherent cohomology dimensions 1, g, g, 1 imply the full Hodge theorem of `PurePolar` including its degree-one cup form.

* `Dimension` lifts all first-page classes except possibly function classes in degree one. Detection of exact one-forms determines the dimension of the first step before any assumption of strictness. The lower bound by conjugation and the upper bound by the first page coincide, giving the missing lifts.
* `Curves` transfers detection and the lower bound from compact complex points by perfect integration. It gives the polarized curve theorem.
* The main module handles the remaining degrees by diagonal vanishing.

The hypotheses specify coherent row groups, with no input on Betti dimensions or strictness.

</details>

## Projective space and its affine charts

For the [projective line](#periodpureproj), two affine charts suffice. In higher dimension, the [Čech calculation for differential forms](#periodpurebott) uses the exterior Euler sequences. It gives [Betti number one in each even degree](#periodpureprojective) from zero to twice the dimension.

<a name="periodpurecoordinates"></a>

<details>
<summary>Absolute Čech rows in affine coordinates · <code>PeriodPureCoordinates</code></summary>

[Lean source](../PeriodPureCoordinates.lean) · [Supporting files](../PeriodPureCoordinates/)

`SharpPeriods.PureCoordinates.verified` connects computations on a finite diagram of complex vector spaces to the ordinary Kähler rows of an algebraic pair whose marked part is empty.

[Indices](../PeriodPureCoordinates/Indices.lean) identifies unmarked indices of the pair with nonempty sets of chart names and matches their signs. [Differential](../PeriodPureCoordinates/Differential.lean) proves the actual horizontal differential is the signed sum of pullbacks. [Model](../PeriodPureCoordinates/Model.lean) uses a compatible system of linear coordinate isomorphisms to identify the full row and its incidence differential.

[Vanishing](../PeriodPureCoordinates/Vanishing.lean) and [Line](../PeriodPureCoordinates/Line.lean) give exactness outside the degree of a generator and identify the group in that degree with the complex line. The degree is shifted by the form degree in the total complex.

[Presentation](../PeriodPureCoordinates/Presentation.lean) constructs the model from compatible algebra isomorphisms. [Atlas](../PeriodPureCoordinates/Atlas.lean) recognizes the isomorphisms on a scheme from the ranges of affine open immersions and their restriction squares. It works for every choice of regions over the given scheme cover.

</details>

<a name="periodpureatlas"></a>

<details>
<summary>Recovering the Čech rings from an affine scheme presentation · <code>PeriodPureAtlas</code></summary>

[Lean source](../PeriodPureAtlas.lean) · [Supporting files](../PeriodPureAtlas/)

The entry point is `SharpPeriods.PureAtlas.verified` in [PeriodPureAtlas.lean](../PeriodPureAtlas.lean).

For a scheme with two affine opens and a specified overlap, `Two` describes the open immersions, their ranges on scheme points and the two restrictions. `Two.charts` identifies the rings of **any** region presentation on this cover with the affine chart algebras when the marked subscheme is empty. The proof uses the universal property of the scheme regions and the open immersions. The resulting ring isomorphisms make both restriction squares commute. `Two.ofIso` transports the presentation along an isomorphism of schemes.

For the polynomial charts joined on the Laurent ring by the reciprocal coordinate, the form filtration on actual Betti cohomology is of Tate type. Strictness, integral polarizability and opposition follow. The same conclusion holds at a geometric fiber if this two-open presentation is available there. `mark X` gives the closed empty subscheme, so that absolute cohomology uses the same relative singular complex as the other comparison results.

</details>

<a name="periodpurespan"></a>

<details>
<summary>Purity from two projective-line charts · <code>PeriodPureSpan</code></summary>

[Lean source](../PeriodPureSpan.lean) · [Supporting files](../PeriodPureSpan/)

[PeriodPureSpan.lean](../PeriodPureSpan.lean) exports `SharpPeriods.PureSpan.verified`.

For a two-open Čech cover, `Absolute` means that the rings in the relative part vanish. The only remaining intersections are the first open, the second open and their overlap. The horizontal differential on the overlap is the second restriction minus the first. On a curve with no forms in degrees greater than one, surjectivity of this differential on functions and injectivity on one-forms imply all the off-diagonal vanishings. This gives strictness, odd-degree vanishing and the Hodge filtration of Tate type.

`Line` describes chart isomorphisms with two copies of the polynomial ring and a Laurent overlap, intertwining the two ordinary restrictions. The affine computations of [PeriodPureCurve](#periodpurecurve) verify both hypotheses for any presentation with these chart coordinates. For a geometric pair the conclusion uses the canonical form filtration and the actual Betti lattice of the given fiber. The statement in this group requires the specified coordinate isomorphisms.

</details>

<a name="periodpuretworows"></a>

<details>
<summary>Curve cohomology from affine coordinates · <code>PeriodPureTwoRows</code></summary>

[Lean source](../PeriodPureTwoRows.lean) · [Supporting files](../PeriodPureTwoRows/)

[`SharpPeriods.PureTwoRows.verified`](../PeriodPureTwoRows.lean) computes the Betti
numbers of the actual complex projective line. In degrees 0 and 2 they are 1.
They are zero in all other degrees. The cohomology here is the dual of singular
homology of the fiber over the identity point of the complex base.

* [Pair](../PeriodPureTwoRows/Pair.lean) identifies the absolute two-chart Čech differential.
* [Model](../PeriodPureTwoRows/Model.lean) and [Coordinates](../PeriodPureTwoRows/Coordinates.lean) identify horizontal
  cohomology with the kernel and cokernel of a linear coordinate presentation,
  including formulas on cycles.
* [Counts](../PeriodPureTwoRows/Counts.lean) and [Dimensions](../PeriodPureTwoRows/Dimensions.lean) convert the four
  entries of a curve Hodge table and strictness into dimensions of de Rham
  cohomology and its filtration.
* [Line](../PeriodPureTwoRows/Line.lean) computes those entries by the Laurent twists 0 and −2.
  The projective-line specialization uses the smooth scheme, cover,
  and strictness proved in [PeriodPureProj](#periodpureproj).

The general dimension formula uses a specified table and strictness.
Perfect integration carries the counts and the degree-two filtration to
the intrinsic Betti space.

</details>

<a name="periodpureproj"></a>

<details>
<summary>The projective line as an actual smooth proper complex scheme · <code>PeriodPureProj</code></summary>

[Lean source](../PeriodPureProj.lean) · [Supporting files](../PeriodPureProj/)

The declaration `SharpPeriods.PureProj.verified` in [PeriodPureProj.lean](../PeriodPureProj.lean) proves the absolute Hodge assertion for the Proj of the polynomial algebra in two degree-one variables. The theorem also applies to any smooth separated family whose ambient fiber is isomorphic to this scheme and whose relative part at that point is empty.

* `Scheme` gives the open immersion of the affine ratio ring of each basic chart, using [the homogeneous localization comparison](../PeriodProj/Naturality.lean). The compatibility proof adapts [SmoothProjective.Geometry](../PeriodSmoothProjective/Geometry.lean) to the original homogeneous generators.
* `Proper` proves that every standard grading of a nonzero finite-type complex algebra has proper structure map. Its degree-zero subring is isomorphic to ℂ.
* `Atlas`, `Normal` and `Laurent` give the general ratio and overlap lemmas. `Pivots` and `Overlap` identify the two charts with polynomial rings and the intersection with the Laurent ring. The restriction maps send the affine coordinates to mutually inverse elements.
* `Line` constructs the cover, verifies smoothness and properness, and proves that the canonical ordinary form filtration on actual singular cohomology is strictly filtered and of Tate type in all degrees. Integral polarizations exist. The real structure is the one from integral cycles.

The result for the projective line requires no cohomology, filtration, comparison or polarization data. The group does not identify a distinguished cup-product polarization.

</details>

<a name="periodpuretwists"></a>

<details>
<summary>Homogeneous twists on the projective cover · <code>PeriodPureTwists</code></summary>

[Lean source](../PeriodPureTwists.lean) · [Supporting files](../PeriodPureTwists/)

`SharpPeriods.PureTwists.verified` collects the Čech calculation for a standard polynomial grading. Let the number of coordinates be N. A direct sum of line bundles whose twists are strictly between −N and 0 has an exact Čech complex. For complex coefficients, classes in the untwisted scalar complex have representatives given by one common constant on the singleton opens and zero on the larger intersections.

[Vanishing](../PeriodPureTwists/Vanishing.lean) clears denominators of a closed cochain and normalizes it one variable at a time. A surviving monomial would have all exponents less than the denominator exponent, and would occur on the full set of coordinates. Its prescribed total degree rules this out. The argument works over any commutative coefficient ring. Removing the augmentation leaves only the image of global homogeneous polynomials.

[Fractions](../PeriodPureTwists/Fractions.lean) identifies localized rank-one sections with elements of the localized polynomial ring of prescribed weight. [Product](../PeriodPureTwists/Product.lean) proves the multiplication rule, identifies weight zero with the ratio algebra and computes the weights of the coordinates and their inverses. [Restriction](../PeriodPureTwists/Restriction.lean) proves that the identifications respect restriction to smaller opens, and identifies the contribution of the augmentation in weight zero.

</details>

<a name="periodpureeuler"></a>

<details>
<summary>Exterior Euler sequences · <code>PeriodPureEuler</code></summary>

[Lean source](../PeriodPureEuler.lean) · [Supporting files](../PeriodPureEuler/)

`SharpPeriods.PureEuler.verified` gives a short exact sequence on each standard affine intersection in complex projective space. In degree n + 1, its terms are the chart's Kähler forms, the differential forms of weight zero on the homogeneous localization, and the degree n Kähler forms on the chart. The arrows are pullback from the ratio algebra and contraction with the Euler vector field. Both commute with restriction. The result also gives the vanishing of chart forms in degrees greater than the projective dimension.

[Basis](../PeriodPureEuler/Basis.lean) localizes the basis of polynomial Kähler differentials and identifies the corresponding basis of exterior powers. [Ambient](../PeriodPureEuler/Ambient.lean) imposes the weight condition separately on each coefficient. In degree n each coefficient has weight −n.

[Retraction](../PeriodPureEuler/Retraction.lean) normalizes coordinates at a pivot and proves injectivity of pullback. [Contraction](../PeriodPureEuler/Contraction.lean) identifies the Euler field and proves it annihilates ratio forms. [Logarithm](../PeriodPureEuler/Logarithm.lean) gives the local section of contraction by wedging with the logarithmic differential of the pivot. [Decomposition](../PeriodPureEuler/Decomposition.lean) proves that every form of weight zero has a horizontal component and a component coming from that section. [Exact](../PeriodPureEuler/Exact.lean) and [Restriction](../PeriodPureEuler/Restriction.lean) assemble the sequence and its compatibility across intersections. The logarithmic section can depend on the pivot. The contraction map is characterized independently of it.

</details>

<a name="periodpurebott"></a>

<details>
<summary>Untwisted Hodge cohomology of projective space · <code>PeriodPureBott</code></summary>

[Lean source](../PeriodPureBott.lean) · [Supporting files](../PeriodPureBott/)

For N homogeneous coordinates and 0 ≤ n < N, the Čech complex of Kähler n-forms on the standard ratio charts has a one-dimensional cohomology group in Čech degree n. All its other cohomology groups vanish. The certificate in `SharpPeriods.PureBott.verified` exhibits a non-boundary class supported in degree n. Every closed cochain equals a unique scalar multiple of this class modulo boundaries. This is the untwisted case of the projective space calculation.

[Diagram](../PeriodPureBott/Diagram.lean) defines the linear incidence differential and the generator certificate. [Connecting](../PeriodPureBott/Connecting.lean) proves that an exact sequence of diagrams with acyclic middle term carries such a generator to the next degree via the connecting map.

[Middle](../PeriodPureBott/Middle.lean) computes the middle term of the exterior Euler sequence coefficient by coefficient in the ordered wedge basis. [Constants](../PeriodPureBott/Constants.lean) identifies the initial class given by the constant 1. [Classes](../PeriodPureBott/Classes.lean) iterates the connecting construction with the local logarithmic section. The resulting representatives can depend on the choice of pivots. The dimension and vanishing results are independent of this choice.

</details>

<a name="periodpureprojective"></a>

<details>
<summary>Complex projective space in every dimension · <code>PeriodPureProjective</code></summary>

[Lean source](../PeriodPureProjective.lean) · [Supporting files](../PeriodPureProjective/)

`SharpPeriods.PureProjective.verified` applies to the projective scheme of the standard polynomial grading over ℂ, with empty marked part. In every dimension d the structure morphism is smooth and proper. The Betti number in degree k is 1 if k is even and 0 ≤ k ≤ 2d. It is 0 otherwise.

The canonical filtration obtained by integration is strict on the de Rham complex. In degree 2n it is full up to step n and zero thereafter. Its conjugate is computed with the actual integral Betti lattice. The two filtrations satisfy opposition, and an integral polarization exists. The theorem does not identify a chosen polarization with a cup product.

[Cover](../PeriodPureProjective/Cover.lean) gives the affine chart presentation of a standard projective scheme, including every nonempty intersection. [Rows](../PeriodPureProjective/Rows.lean) combines the [diagonal calculation](#periodpurebott) with the [scheme-pair row comparison](#periodpurecoordinates). [Isomorphism](../PeriodPureProjective/Isomorphism.lean) transports a presentation along a scheme isomorphism.

[Space](../PeriodPureProjective/Space.lean) constructs the smooth proper scheme and transfers the resulting groups through perfect integration. The [main theorem](../PeriodPureProjective.lean) also treats a scheme fiber isomorphic to this projective space in the geometric period language, when the marked fiber is empty. It uses the comparison that respects the integral lattices and gives the dimensions and steps directly on the singular period space of the pair.

</details>

<a name="periodpurecompact"></a>

<details>
<summary>Compactness of complex projective points · <code>PeriodPureCompact</code></summary>

[Lean source](../PeriodPureCompact.lean) · [Supporting files](../PeriodPureCompact/)

`SharpPeriods.PureCompact.verified` proves compactness for the complex points of any homogeneous Proj generated by finitely many elements of degree one. It also applies to schemes presented by a closed immersion into projective space. Here compactness concerns the analytic topology on complex points.

[Box](../PeriodPureCompact/Box.lean) identifies the character space of an affine algebra with a closed subset in the coordinates of a generating family. The part in the closed unit polydisc is compact. [Overlap](../PeriodPureCompact/Overlap.lean) lifts a character to any intersection where the new coordinate is nonzero. [Projective](../PeriodPureCompact/Projective.lean) changes the pivot to a coordinate of maximum modulus. The resulting ratios have modulus at most one, so finitely many compact sets cover the point space.

</details>

## Local primitives and holomorphic periods

A [singular cocycle built from local primitives](#periodpuregerms) measures endpoint differences on short edges. On a compact smooth pair, the [trivial intersection of the first Hodge step with its conjugate](#periodpurereality) reduces opposition in degree one to a [dimension equality](#periodpureone).

<a name="periodpuregerms"></a>

<details>
<summary>Integration by local primitives · <code>PeriodPureGerms</code></summary>

[Lean source](../PeriodPureGerms.lean) · [Supporting files](../PeriodPureGerms/)

`SharpPeriods.PureGerms.verified` glues germs of complex functions to a **unique ordinary singular one-cocycle** whenever the differences on overlaps are locally constant. The cocycle on a sufficiently small simplex is the value at the final vertex minus the value at the initial vertex. The coherence condition is necessary in spaces with bases of path-connected neighborhoods. This gives a way to integrate even on continuous paths.

The proof uses arbitrary open covers. The subdivision homotopy vanishes on points, so subdivision leaves the integral of a small one-chain unchanged. A locally closed cochain on small simplices thus vanishes on every small chain which is a boundary in the whole space. The resulting extension to singular simplices is unique. Pullback agrees with the map dual to the ordinary singular homology map. These facts apply to noncompact open subsets, including complements of marked points.

</details>

<a name="periodpureperiods"></a>

<details>
<summary>Detecting a closed one-form through integration · <code>PeriodPurePeriods</code></summary>

[Lean source](../PeriodPurePeriods.lean) · [Supporting files](../PeriodPurePeriods/)

`SharpPeriods.PurePeriods.verified` concerns a smooth affine algebra over $\mathbb C$ and an algebraic closed one-form $\eta$. Suppose a real function $u$ on the complex points has endpoint differences given by the imaginary parts of the actual integrals of $\eta$ on tame edges. Then $u$ is continuous and satisfies the local maximum principle. If $u$ is locally constant, $\eta=0$ as an algebraic differential form.

No continuity of the input function is required. `Paths` uses the comparison between ordinary and tame chains on open sets to replace a continuous path by a tame chain with the same boundary. `Scalar` proves the endpoint formula by the cochain Stokes theorem. `Local` identifies the potential up to a constant with the imaginary part of a holomorphic primitive. `Framed` uses reducedness and the complex points to detect each algebraic coefficient. The entry module applies the framed theorem on a cover by standard smooth principal opens and uses localization of Kähler differentials to descend vanishing.

The final detection statement tests **every tame edge**, including edges whose endpoints differ. A separate global argument is necessary when only periods on cycles are real.

</details>

<a name="periodpurepotential"></a>

<details>
<summary>Holomorphic primitives and the maximum principle · <code>PeriodPurePotential</code></summary>

[Lean source](../PeriodPurePotential.lean) · [Supporting files](../PeriodPurePotential/)

`SharpPeriods.PurePotential.verified` gives a local holomorphic primitive for closed one-forms in an analytic coframe. It also gives the maximum principle for the imaginary part of the primitive, and a compactness argument for globally defined real potentials.

The local coordinates are a local homeomorphism into a finite-dimensional complex vector space. Holomorphic functions are represented by analytic germs in these coordinates. `Primitive` solves the Euler equation for each coefficient and uses symmetry of second derivatives to prove that the solutions are closed. Contracting with the radial vector then produces a scalar primitive. `Models` passes the coefficient equations between the coordinate space and the original domain.

`Maximum` applies the maximum modulus principle to the exponential of the normalized primitive. At a local maximum of the imaginary part the whole primitive is locally constant and every coordinate derivative vanishes. The entry module descends this local principle under continuous open maps. On a compact locally connected space, each connected component is compact and open. The locus of the maximum in each component is both open and closed, hence fills the component.

</details>

<a name="periodpurelocal"></a>

<details>
<summary>Singular representatives of integrated closed one-forms · <code>PeriodPureLocal</code></summary>

[Lean source](../PeriodPureLocal.lean) · [Supporting files](../PeriodPureLocal/)

`SharpPeriods.PureLocal.verified` identifies the first step on absolute degree-one Betti cohomology with an explicit condition on ordinary singular cocycles. It works for Čech diagrams and for any smooth separated quasicompact scheme over the complex numbers with an empty marked subspace and the specified affine cover. A class in the first step has a single ordinary cocycle that equals integration on every tame edge of each affine chart. Under any regular pullback to a smooth coordinate sheet, on a neighborhood of every point its value on **every continuous edge** is the difference of a holomorphic primitive at the endpoints. The partial derivatives of the primitive recover the algebraic one-form exactly.

* `Representative` compares algebraic integration with the augmentation of the singular cochain complex and glues the resulting degree-zero correction.
* `Primitives` uses the holomorphic Poincaré lemma on smooth coordinates. A comparison of tame chains with ordinary chains extends the endpoint formula to arbitrary continuous edges.
* The main module proves uniqueness of the period class by subdivision in the affine cover. It transfers the characterization to the intrinsic form-degree filtration using `DeligneCech`.

The converse includes the given closed algebraic form and the equality with its integrals. This theorem does not assume that all holomorphic functions are algebraic.

</details>

<a name="periodpurecharts"></a>

<details>
<summary>Smooth schemes of complex dimension one · <code>PeriodPureCharts</code></summary>

[Lean source](../PeriodPureCharts.lean) · [Supporting files](../PeriodPureCharts/)

`SharpPeriods.PureCharts.verified` constructs a conformal atlas for the complex points of a smooth separated quasicompact curve. On the absolute degree-one Betti space it proves that the intrinsic first step consists of classes having local holomorphic primitives. More precisely, it proves **containment** in the space `PureDisk.periods`. That space is independent of the choice of algebraic charts. When the space of complex points is compact, the first step is isotropic for the singular cup product and every nonzero class in it has nonzero product with its conjugate.

* `Rational` expresses changes of algebraic coordinates locally as fractions of regular functions. It proves holomorphicity of transitions and independence of the atlas.
* `Framed` passes from a standard smooth coordinate sheet with one independent variable to a conformal chart. The coordinate parameter is the evaluation of an actual regular function.
* `Dimension` obtains such sheets from the scheme-theoretic relative dimension, using the rank of Kähler differentials.
* The main module applies these constructions to the absolute degree-one filtration of the natural Čech diagram and invokes the singular cup relations. Separatedness supplies the Hausdorff property.

Compactness of the complex points is distinct from quasicompactness of the scheme. No dimension equality for its Betti cohomology is used to prove these relations.

</details>

<a name="periodpuretangent"></a>

<details>
<summary>Analytic evaluation of Kähler forms · <code>PeriodPureTangent</code></summary>

[Lean source](../PeriodPureTangent.lean) · [Supporting files](../PeriodPureTangent/)

`SharpPeriods.PureTangent.verified` evaluates algebraic functions and differential one-forms on any open affine chart of a scheme with an algebraic conformal atlas. The functions are holomorphic. The value of a form at a complex point is its coefficient in that point's centered coordinate. Local expressions for this field, using the derivative of the coordinate change, are holomorphic.

Evaluation sends $df$ to the derivative of the evaluated function. Multiplication by functions and restriction to a smaller affine chart commute with this operation. The proof uses the universal property of Kähler differentials at each character, then expands forms as finite sums of symbols. The evaluation outside a chart is extended by zero for convenience. All statements on forms use only points inside the specified domains.

</details>

<a name="periodpurereality"></a>

<details>
<summary>No nonzero holomorphic one-form class has real periods · <code>PeriodPureReality</code></summary>

[Lean source](../PeriodPureReality.lean) · [Supporting files](../PeriodPureReality/)

`SharpPeriods.PureReality.verified` proves that in degree one the canonical Hodge step $F^1$ has zero intersection with its conjugate for the integral Betti lattice. The scheme and its closed subspace are smooth over a point. The hypotheses include separatedness, quasi-compactness, and compactness of the analytic complex points. [`PeriodPureCompact`](#periodpurecompact) supplies analytic compactness for closed projective embeddings and standard projective presentations.

The proof first handles any compact Čech atlas with smooth affine rings in level zero. It makes no dimension assumption. If the class of a pure form-degree one cocycle is fixed by Betti conjugation, then the **cocycle itself** vanishes.

- `Cochains` represents a conjugation-fixed class by a real singular cocycle. Comparison with integration gives a cochain whose coboundary agrees with the imaginary part of the integrated form.
- `Nodes` reads this cochain on points. Its coboundary measures endpoint differences within charts and alternating differences across intersections.
- `Overlap` uses the two opposite Čech signs to glue the imaginary parts of the point values to a single real function.
- `Compact` applies [`PeriodPurePeriods`](#periodpureperiods) and the maximum principle componentwise. This forces the algebraic one-form to vanish. The real and imaginary parts of a class in the intersection with the conjugate are both fixed by conjugation.
- The entry module identifies this conjugation with the one from integral cycles on the actual scheme pair, using the canonical comparison of [`PeriodDeligneCech`](deligne.md#perioddelignecech).

The theorem proves disjointness. Full opposition in degree one also requires a dimension or spanning argument. A polarization requires further information about the lattice.

</details>

<a name="periodpureone"></a>

<details>
<summary>Opposition in degree one and the rank-two Riemann form · <code>PeriodPureOne</code></summary>

[Lean source](../PeriodPureOne.lean) · [Supporting files](../PeriodPureOne/)

`SharpPeriods.PureOne.verified` proves that on a smooth compact scheme pair over a point, the first Hodge step in degree one has dimension at most half the Betti number. Opposition holds in degree one if and only if equality holds. The compactness hypothesis concerns the analytic complex points as well as the underlying scheme.

For every projective reciprocal hyperelliptic curve described by `PureHyperelliptic.Data`, `scheme` proves strictness and opposition in **every degree**. The result needs no symmetry of the branch polynomial. `isomorphic` and `fiber` pass it to isomorphic smooth schemes and actual geometric fibers, with their integral Betti conjugation.

In rank two, `Area` and `Elliptic` prove that the opposed line determines a unique positive alternating integral form taking the value one on some pair of lattice vectors. The lattice determinant gives such a form up to sign. An opposed generator and its conjugate span the space, and positivity settles the sign. `rank_two` applies this argument to the actual degree-one integral lattice whenever the Betti number is two and the first Hodge step is a line. `elliptic_scheme` and `elliptic_fiber` give integral polarized Hodge structures for every genus-one reciprocal model.

In higher genus this group proves opposition and polarizability outside degree one. [`PeriodPureHyperHodge`](#periodpurehyperhodge) supplies degree-one polarizations for models with the stated rotation spectrum. The rank-two argument does not identify the form with a geometric cup product.

</details>

## The sign of the cup product

Start with the [integral cup product on Betti classes](#periodpurecup). The [cup relations on a compact surface](#periodpuredisk) constrain holomorphic periods. With the stated rank and dimension hypotheses, [choosing the sign of a primitive two-cycle](#periodpureriemann) gives an integral Riemann form. Unimodularity is a separate question.

<a name="periodpurecup"></a>

<details>
<summary>Singular cup products of period classes · <code>PeriodPureCup</code></summary>

[Lean source](../PeriodPureCup.lean) · [Supporting files](../PeriodPureCup/)

The theorem `SharpPeriods.PureCup.verified` constructs and characterizes the degree-one cup product on the actual complex Betti spaces of a topological space paired with the empty subspace. No finiteness assumption is needed for the product or its integrality. Where integral homology is finitely generated, the conjugation agrees with that defined by the full Betti lattice.

* `Singular` characterizes singular cochains representing a class by evaluation on every cycle. Those representing zero in positive degree are exactly the coboundaries.
* `Product` evaluates the Alexander–Whitney cochain on the first and last edge of a triangle. Calculations on triangles and tetrahedra prove the cocycle identity, the coboundary formula for the symmetric part and compatibility with changing representatives.
* `Pairing` descends the product to a skew-symmetric bilinear map and characterizes its vanishing by exactness.
* `Conjugation` compares coefficientwise conjugation with its action on periods.
* `Integral` lifts integral singular cocycles, represents every integral homology class by an integral chain after coefficient change, and identifies the classes of integer-valued cocycles with the Betti lattice. The product preserves this lattice.

The result does not require a fundamental class or assert Poincaré duality.

</details>

<a name="periodpuresurface"></a>

<details>
<summary>Stokes' theorem on compact complex curves · <code>PeriodPureSurface</code></summary>

[Lean source](../PeriodPureSurface.lean) · [Supporting files](../PeriodPureSurface/)

`SharpPeriods.PureSurface.verified` constructs a finite smooth partition of unity subordinate to holomorphic coordinate charts on a compact Hausdorff space. For a real $C^1$ one-form given by compatible local covectors, it proves that the integral of its exterior derivative, computed in these charts with the partition, is zero.

`Calculus` identifies the real Jacobian of a holomorphic change of coordinates as the squared absolute value of its complex derivative. It computes the derivative of $`du+f\,dg-g\,df`$ as $`2\,df\wedge dg`$. `Plane` proves integration by parts with compact support. `Chart` and `Weights` construct scalar cutoffs and normalize a finite family of bump functions. `Exchange` proves the change-of-variables formula on chart overlaps. The entry module sums these formulas to cancel the derivatives of the partition.

The resulting obstruction is useful for detecting cohomology. If the local exterior derivative is everywhere nonnegative, then through each point there is a chart in which its density is zero there. All derivatives, supports and integrals refer to actual functions in complex coordinates.

</details>

<a name="periodpurepositive"></a>

<details>
<summary>The area obstruction for holomorphic primitives · <code>PeriodPurePositive</code></summary>

[Lean source](../PeriodPurePositive.lean) · [Supporting files](../PeriodPurePositive/)

`SharpPeriods.PurePositive.verified` handles holomorphic local primitives on a compact Hausdorff complex curve. Their differences are locally constant on overlaps. Suppose there are real functions $p_i$ in the charts, with no regularity assumed, such that the germs in $y$ of

$$p_i(y)-p_i(x)+\operatorname{Im}\bigl(\overline{f_i(x)}f_i(y)\bigr)$$

agree near each common point $x$. Then the derivatives of all the primitives $f_i$ vanish and the primitives are locally constant.

`Branches` subtracts the same weighted average of the $p_i$ in every chart. The resulting functions are smooth, because each chart difference is smooth on its overlap. The entry module differentiates the common germs to obtain a globally compatible real one-form. Its exterior derivative has density $2|f_i'|^2$. Stokes' theorem and the change of coordinates force each derivative to vanish.

The compatibility equation is a local criterion. To use it for a singular cup product, one must construct the functions $p_i$ from a cochain primitive.

</details>

<a name="periodpuredisk"></a>

<details>
<summary>Cup relations for compact Riemann surfaces · <code>PeriodPureDisk</code></summary>

[Lean source](../PeriodPureDisk.lean) · [Supporting files](../PeriodPureDisk/)

For a conformal atlas, `periods` consists of classes represented by singular cocycles that locally measure the change of a holomorphic function between the endpoints of each edge. Theorem `SharpPeriods.PureDisk.verified` proves that this subspace is isotropic for the singular cup product. On a compact Hausdorff surface the product of the conjugate of a nonzero such class with that class is nonzero. In particular the subspace meets its conjugate trivially.

* `Simplices` proves that local equalities on all sufficiently small simplices imply equality of the represented classes by subdivision.
* `Primitives` cones continuous simplices in a convex chart to construct a primitive for every locally closed one-cochain there.
* `Atlas` restricts conformal charts to disks and proves agreement of the local increments.
* `Area` converts a singular primitive of the product with the conjugate to the local functions in `PurePositive`. Stokes' theorem forces all holomorphic branches to be locally constant.
* `Isotropy` uses a holomorphic antiderivative of the product of one local potential with the derivative of the other. Correcting the product cochain by this potential gives compatible edge values. Their differential agrees with the cup product on small triangles.

The two relations concern period classes with local holomorphic primitives. They do not by themselves identify this space with an algebraic Hodge filtration or determine its dimension.

</details>

<a name="periodpurerotation"></a>

<details>
<summary>A criterion for integral polarization in weight one · <code>PeriodPureRotation</code></summary>

[Lean source](../PeriodPureRotation.lean) · [Supporting files](../PeriodPureRotation/)

[`SharpPeriods.PureRotation.verified`](../PeriodPureRotation.lean) treats
a full integral lattice, its intrinsic complex conjugation, and a filtration
of width one. Its rotation criterion needs three pieces of data.

1. The first step has half the complex dimension of the whole space.
2. A complex-linear endomorphism `T` preserves the lattice.
3. The first step lies in the sum of the eigenspaces for upper-half-plane
   roots of unity of a common positive order `m`.

The theorem proves equality with that eigenspace sum, `T^m = 1`,
opposition for the given conjugation, and existence of an integral polarization.
Repeated eigenvalues are allowed.

* [Riemann](../PeriodPureRotation/Riemann.lean) constructs the polarized Hodge structure from
  the Riemann bilinear relations and identifies the opposed summands.
* [Average](../PeriodPureRotation/Average.lean) sums a positive symmetric integral form over
  powers of `T` to obtain `Q`. The alternating form is
  `Q(x,Ty) − Q(Tx,y)`.
* [Spectrum](../PeriodPureRotation/Spectrum.lean) proves orthogonality and positivity on the
  spectral summands. The entry point gives a coordinate test for the
  eigenspace condition and removes any need to assume periodicity on the
  entire space.

The initial positive symmetric form may be chosen using an integral basis.
The resulting polarization is integral and need not be principal.

</details>

<a name="periodpureriemann"></a>

<details>
<summary>Orienting the cup product in weight one · <code>PeriodPureRiemann</code></summary>

[Lean source](../PeriodPureRiemann.lean) · [Supporting files](../PeriodPureRiemann/)

`SharpPeriods.PureRiemann.verified` applies to compact Hausdorff spaces with a conformal atlas, finitely generated first and second integral homology, and second Betti number one. If a complex subspace of the first Betti space has local holomorphic primitives and half the ambient dimension, it equals the full holomorphic period subspace. The singular cup product evaluated on a suitably signed primitive second integral homology class gives an integral Riemann form. The bilinear form is unique among these choices. If the subspace is nonzero then the oriented class is also unique modulo torsion.

`Orientation` obtains a primitive generator of integral homology modulo torsion in degree two. `Sign` shows that a real quadratic form with no nontrivial zeros has constant sign. The main module combines these two arguments with the two cup relations in `PureDisk` to obtain the Hodge–Riemann conditions. The result implies opposition and polarizability via `PureRotation.Riemann`.

The theorem takes a dimension equality as a hypothesis and does not assert unimodularity of the bilinear form.

</details>

## Purity for smooth projective curves

The [intrinsic curve theorem](#periodpureintrinsic) needs no coordinates as input. [Projection to the line](#periodpureprojection) gives two charts finite over the affine line. In the [two-chart calculation](#periodpureserre), trace duality relates the transition matrices for functions and one-forms, giving the dimensions needed for purity and polarization.

<a name="periodpureintrinsic"></a>

<details>
<summary>Smooth projective complex curves · <code>PeriodPureIntrinsic</code></summary>

[Lean source](../PeriodPureIntrinsic.lean) · [Supporting files](../PeriodPureIntrinsic/)

`SharpPeriods.PureIntrinsic.verified` takes an integral complex scheme `X` smooth of relative dimension one and projective over ℂ. Here `Projective X` means the existence of a closed immersion over ℂ into some ordinary projective space. The theorem produces properness, compactness of the complex points, and `Conclusion X`.

In `Conclusion`, the `PureHyperHodge.Curve` result includes strictness of the differential in the form filtration on the algebraic Čech complexes, the canonical integral Betti Hodge structures in all degrees and the Betti numbers 1, 2g, 1. The `PurePolar.Realized` result includes the polarization in degree one given by the singular cup product on a signed primitive generator of the top integral homology modulo torsion. It also identifies the top Hodge step with periods of holomorphic local primitives for every compatible algebraic atlas. The genus `g` is obtained in the proof. The hypotheses involve neither a choice of coordinates nor a Hodge theoretic input. `transfer` applies to all isomorphic smooth absolute pairs. `fiber` applies to a smooth geometric pair with empty mark on a fiber isomorphic to `X`.

`Separable` computes the rank of the differentials after tensoring with the fraction fields in an integral extension. The algebraic field extension is separable in characteristic zero, hence formally étale. `Degree` applies Noether normalization and relates relative dimension to this rank on a nonempty standard smooth chart. `Model` obtains a dimension-two graded domain using [`PeriodPureEmbedded`](#periodpureembedded). [`PeriodPureProjection`](#periodpureprojection) then supplies the Hodge structure and polarization.

This statement concerns individual smooth integral curves. It does not construct the variation or a family of generators for top homology.

</details>

<a name="periodpurecone"></a>

<details>
<summary>Standard graded rings from affine coordinates · <code>PeriodPureCone</code></summary>

[Lean source](../PeriodPureCone.lean) · [Supporting files](../PeriodPureCone/)

[`SharpPeriods.PureCone.verified`](../PeriodPureCone.lean) constructs the
complex algebra generated by `qᵢ t` in `B[t]` for any complex algebra `B`
and any family of elements `qᵢ`.

* [Grading](../PeriodPureCone/Grading.lean) constructs and proves the direct sum decomposition
  by powers of `t`. Evaluation at `t = 1` distinguishes elements of equal
  degree. The ring is standard graded, with the displayed generators.
* [Affine](../PeriodPureCone/Affine.lean) embeds a ratio chart into `B` when the chosen
  denominator coordinates are units there. Clearing a denominator reduces
  injectivity to evaluation on a homogeneous numerator.
* The entry point also proves properness over the complex base when the
  coordinate family is finite and `B` is nontrivial.

No domain hypothesis is needed on the coefficient ring. The affine
embeddings provide explicit coordinate comparisons on overlaps.

</details>

<a name="periodpureembedded"></a>

<details>
<summary>Integral projective schemes · <code>PeriodPureEmbedded</code></summary>

[Lean source](../PeriodPureEmbedded.lean) · [Supporting files](../PeriodPureEmbedded/)

`SharpPeriods.PureEmbedded.verified` accepts an integral complex scheme with a closed immersion in projective space. The ambient space is the Proj of the polynomial ring in `m` variables. The theorem finds a nonempty affine chart of the scheme and presents the **whole scheme** over ℂ as the Proj of a standard graded domain. The transcendence degree of the homogeneous coordinate ring is one greater than that of the chart.

For the chart ring `B`, the ambient coordinate ratios give generators `q` of `B`, including 1. The subalgebra of `B[T]` generated by the elements `qᵢ T` defines the model. Inverting the pivot recovers the original chart by an algebra isomorphism. The chart is schematically dense in both closed subschemes of the ambient projective space. Their ideal sheaves therefore agree, and the closed immersion lifting property gives the isomorphism. Multiplication by powers of `T` clears arbitrary polynomials into the subalgebra, which proves the transcendence degree formula.

The construction works in arbitrary dimension. Smoothness enters the curve application in [`PeriodPureIntrinsic`](#periodpureintrinsic).

</details>

<a name="periodpurenormalization"></a>

<details>
<summary>Graded Noether normalization · <code>PeriodPureNormalization</code></summary>

[Lean source](../PeriodPureNormalization.lean) · [Supporting files](../PeriodPureNormalization/)

`SharpPeriods.PureNormalization.verified` constructs a system of algebraically independent linear forms in a standard graded complex domain. Their number is both the Krull dimension and the transcendence degree of the ring. The ring is integral over the polynomial algebra on these forms.

`System` records two further consequences useful on projective charts. Every prime containing the new forms contains all the original generators. After mapping to any complex algebra and multiplying the coordinates by a common element, integrality of the new coordinates over a base algebra implies integrality of the original coordinates.

`Homogeneous`, `Coefficient` and `Integral` produce a monic equation from a homogeneous relation by choosing an exterior direction. `Elimination` repeats the step until the remaining forms are independent. `Extension` and the entry point compare dimensions using chains of prime ideals and transcendence degree.

</details>

<a name="periodpureprojection"></a>

<details>
<summary>Smooth integral projective curves · <code>PeriodPureProjection</code></summary>

[Lean source](../PeriodPureProjection.lean) · [Supporting files](../PeriodPureProjection/)

`SharpPeriods.PureProjection.verified` proves the pure Hodge conclusion for the smooth Proj of any standard graded complex domain of finite type and Krull dimension two. Transcendence degree two can be used instead. The result includes strictness of the intrinsic form filtration, the Hodge numbers for some genus, polarized integral Hodge structures in every degree, and realization of the degree-one polarization by the signed singular cup product. It transfers along isomorphisms, including to absolute smooth fibers.

The statement uses the ordinary homogeneous coordinate ring as the presentation of a projective curve. It requires that the algebra be generated by its degree-one part. It places no condition on equations, embedding dimension, genus, arithmetic normality, a chosen affine atlas or a cohomology group.

* `Standard` reduces to a finite family of linear generators and applies `PureNormalization`.
* `Direction` adds two independent, normalizing linear forms to the original generators.
* `Pivots` and `Finite` prove that the two affine rings are domains, finite and faithful over the polynomial rings generated by the coordinate ratios.
* `Torus` and `Bases` identify the Laurent actions and extend the two bases to the overlap.
* `Atlas` proves coverage on scheme points, identifies the intersections, and applies `PureSerre`. The entry point also deduces properness and compactness.

This is an absolute theorem in dimension one. It uses no assumption about Betti ranks, degeneration, duality, opposedness or polarizability.

</details>

<a name="periodpureduo"></a>

<details>
<summary>Curves covered by two possibly different affine schemes · <code>PeriodPureDuo</code></summary>

[Lean source](../PeriodPureDuo.lean) · [Supporting files](../PeriodPureDuo/)

`SharpPeriods.PureDuo.verified` accepts an affine cover by two opens and their affine overlap, specified by algebra maps that may have different source rings. The two dimension computations in `Data` refer to ordinary kernels and cokernels of the restriction differences on functions and one-forms. With the stated smoothness, dimension, separation and compactness assumptions these computations imply the integral Hodge theorem in all degrees including the singular cup polarization.

`Rows` identifies the kernels and cokernels with the appropriate Čech groups. `Atlas` constructs the actual scheme-theoretic cover, proves transport along isomorphisms and shows how to read smooth relative dimension from the two charts. The main module combines these results with `PureDiamond`.

This criterion requires no separate degeneration hypothesis or computation of the exterior derivative on the overlap.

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

`Separable` and `Line` differentiate a polynomial relation of minimal degree. Over the fraction field, every differential is a multiple of the pullback of the base form. `Higher` deduces vanishing of higher forms by proving projectivity of the exterior powers. `Injective` proves injectivity of the trace map when the base derivation takes the value one. `Cotangent` and `Principal` use the jet modulo the square of a closed-point ideal and Nakayama’s lemma to construct a local generator of each nonzero such ideal in a Noetherian algebra.

</details>

<a name="periodpuretrace"></a>

<details>
<summary>Trace of Kähler differentials · <code>PeriodPureTrace</code></summary>

[Lean source](../PeriodPureTrace.lean) · [Supporting files](../PeriodPureTrace/)

`SharpPeriods.PureTrace.verified` constructs an algebra-linear map from absolute Kähler differentials of a finite free algebra to its dual over the base. It takes a derivation `d` on the base and uses multiplication matrices `ρ` in a basis. The formula on generators is `dx ↦ (y ↦ tr(ρ(y) dρ(x)))`.

`Matrices` and `Connection` define the dual module action and prove the Leibniz rule by cyclicity of trace. `Invariant`, `Forms` and `Transition` prove compatibility with changes of basis and with an algebra map taking a basis to a basis after extension of scalars. A factor in the transformation law of the base derivation also multiplies the trace formula. Naturality holds for the de Rham forms and pullbacks used by the comparison theorem.

</details>

<a name="periodpuredifferent"></a>

<details>
<summary>Perfect trace duality over an affine line · <code>PeriodPureDifferent</code></summary>

[Lean source](../PeriodPureDifferent.lean) · [Supporting files](../PeriodPureDifferent/)

`SharpPeriods.PureDifferent.verified` identifies the module of algebraic one-forms on a smooth complex domain, finite free over the polynomial or Laurent polynomial ring, with its dual over that ring. The isomorphism is the explicit matrix trace of `PureTrace`. The conclusion holds at ramification points as well.

The general statement accepts any base with a Kähler generator, a coordinate with derivative one, and a principal parameter of derivative one at each character. The extension is a complex domain of finite type with projective Kähler module.

* `Point` represents a functional supported at a character by an element with constant coordinates in the algebra basis. Its multiplication matrix specializes to rank one.
* `Residue` divides products by the base parameter and differentiates the matrix equation. Vanishing against the trace pairing forces the quotient to vanish at the chosen point. A local generator of the point ideal from `PureFiniteLine` gives a contradiction.
* `Parameter` supplies the parameters on the line and the punctured line.

The proof uses `TransverseSpecialization.simple` to detect a proper image in the finite dual module by a simple quotient supported at a complex character.

</details>

<a name="periodpurebirkhoff"></a>

<details>
<summary>Birkhoff–Grothendieck factorization · <code>PeriodPureBirkhoff</code></summary>

[Lean source](../PeriodPureBirkhoff.lean) · [Supporting files](../PeriodPureBirkhoff/)

`SharpPeriods.PureBirkhoff.verified` takes any invertible square matrix `A` over the complex Laurent polynomial ring. It constructs invertible polynomial matrices `W,E` and integers `dᵢ` such that `A(t) E(1/t) = W(t) diag(t^dᵢ)`.

`Factor` clears negative powers. If the resulting west determinant is not a unit, it vanishes at zero. `Column` chooses a dependence at zero and selects an index of least weight in its support. `Change` performs compatible operations in the two polynomial rings. Division of the new west column by the variable lowers the determinant degree. Taking a factorization of minimal degree finishes the proof.

The theorem concerns transition matrices on the two standard charts of the projective line. It does not assert uniqueness of the weights.

</details>

<a name="periodpurelaurent"></a>

<details>
<summary>Split coherent cohomology over the projective line · <code>PeriodPureLaurent</code></summary>

[Lean source](../PeriodPureLaurent.lean) · [Supporting files](../PeriodPureLaurent/)

Theorem `SharpPeriods.PureLaurent.verified` computes the kernels and cokernels of a finite direct sum of two-chart Laurent twist differentials. Taking the dual degrees and subtracting two exchanges the two dimensions. When a curve's functions and one-forms admit these two coordinate descriptions and the space of global functions has dimension one, this gives the four row dimensions needed for the integral Hodge theorem.

The sequence of weights $0,-d,\ldots,-md$ with $d\gt 0$ gives a one-dimensional kernel and a cokernel of dimension $g$, where $2g=m((m+1)d-2)$. The module `Twists` constructs both the kernel and the cokernel coordinates. The main module records the coordinate hypotheses and derives the genus formula.

</details>

<a name="periodpureserre"></a>

<details>
<summary>Curves finite over the projective line · <code>PeriodPureSerre</code></summary>

[Lean source](../PeriodPureSerre.lean) · [Supporting files](../PeriodPureSerre/)

`SharpPeriods.PureSerre.verified` proves the coherent dimension table and Hodge conclusions from a two-chart presentation by smooth integral algebras. The algebraic input `Raw` consists of bases over the line on each chart which are still bases over the punctured line on the intersection. Its transitions preserve the two base maps `x ↦ t` and `x ↦ 1/t`.

* `Basis` and `Frame` apply Birkhoff–Grothendieck factorization to the two bases.
* `Differentials` uses perfect trace duality to identify the transition weights for forms as `−2−dᵢ` when the weights for functions are `dᵢ`.
* `Constants` proves that the algebra of global functions is a finite-dimensional complex domain and hence the scalars.
* `Dimension` localizes the rank computation on the Kähler module and obtains smoothness of relative dimension one.

The geometric conclusion applies to a smooth separated absolute scheme with these chart rings, quasi-compact scheme and compact space of complex points. It gives polarized integral Hodge structures in every degree, strictness, and the signed cup form in degree one. No choice of a Hodge filtration or duality map is required. The duality assertion computes the dimensions of the coherent rows and their transition frames.

</details>

## Explicit equations and examples

Use the [reciprocal hyperelliptic models](#periodpurehyperhodge) for examples in each genus. For a [monic cover](#periodpuremonicproj) or a [plane curve](#periodpureplane), check the smoothness criterion before using the Hodge conclusions.

<a name="periodpurecurve"></a>

<details>
<summary>Free Kähler differentials and affine transitions for curves · <code>PeriodPureCurve</code></summary>

[Lean source](../PeriodPureCurve.lean) · [Supporting files](../PeriodPureCurve/)

The declaration `SharpPeriods.PureCurve.verified` in [PeriodPureCurve.lean](../PeriodPureCurve.lean) records the algebra used in the curve calculations.

For an algebra whose Kähler module has a specified generator and dual derivation, the complex in degrees zero and one identifies with two copies of the algebra. Its differential is the derivation, and higher form modules vanish. Pullback acts on degree-one coefficients by the chain rule. The proofs apply to the ordinary form modules used by the integration comparison.

For the two polynomial charts with overlap the Laurent ring, the maps send the coordinate to `T 1` and `T (-1)`. The differential `delta s` subtracts the second restriction multiplied by `T s` from the first. Its kernel is explicitly parametrized by the coefficients in powers 0 through `s`. Its cokernel has coordinates on the missing powers strictly between `s` and 0. Their dimensions are max(0, s+1) and max(0, −1−s) for every integer s.

These computations give the off-diagonal vanishing for the two charts of the projective line. The differential of the reciprocal coordinate contributes a factor −T⁻². The group is about the affine rings and their transitions. Identifying the charts with opens in a scheme and computing its integrated filtration require the additional Čech comparison.

</details>

<a name="periodpuredouble"></a>

<details>
<summary>Differentials on a quadratic curve · <code>PeriodPureDouble</code></summary>

[Lean source](../PeriodPureDouble.lean) · [Supporting files](../PeriodPureDouble/)

[`SharpPeriods.PureDouble.verified`](../PeriodPureDouble.lean) treats a ring
of the form `R[y]/(y² − f)`, implemented as `QuadraticAlgebra R f 0`.
Start with a Kähler generator on `R`, with dual derivation `D`, and
Bézout coefficients for `f` and `D(f)/2`.

* [Algebra](../PeriodPureDouble/Algebra.lean) gives the universal evaluation map and the two
  coordinates of a change of variables.
* [Derivation](../PeriodPureDouble/Derivation.lean) extends `yD` to the cover by sending
  `y` to `D(f)/2`.
* [Generator](../PeriodPureDouble/Generator.lean) constructs a global Kähler generator whose
  product with `y` is the pullback of the base generator. Its expression
  using the Bézout coefficients is regular through the branch points.
* [Transition](../PeriodPureDouble/Transition.lean) proves the chain rule and the transition
  law for all one-forms.
* [Smooth](../PeriodPureDouble/Smooth.lean) corrects arbitrary lifts across square-zero ideals.
  This proves smoothness of the cover over the complex numbers whenever
  the base ring is smooth.

This group concerns the affine ring and its actual Kähler module.
It makes no properness or cohomology assumption.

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

* [Branch](../PeriodPureHyperelliptic/Branch.lean) constructs the overlap and the transition of the
  regular Kähler generators. [Polynomial](../PeriodPureHyperelliptic/Polynomial.lean) gives the
  example `f(x) = x^(2g+2) + 1` for every natural `g`.
* [Deltas](../PeriodPureHyperelliptic/Deltas.lean) and [Rows](../PeriodPureHyperelliptic/Rows.lean) separate the constant and linear
  coefficients in `y`. The functions have twists 0 and `−g−1`,
  and the differentials have twists `g−1` and −2.
* [Degeneration](../PeriodPureHyperelliptic/Degeneration.lean) proves a strictness criterion for arbitrary
  two-chart curves. [Strict](../PeriodPureHyperelliptic/Strict.lean) checks it by proving that global
  functions are constant and a Laurent derivative has residue zero.
* [Highest](../PeriodPureHyperelliptic/Highest.lean) and [Holomorphic](../PeriodPureHyperelliptic/Holomorphic.lean) give coordinates
  on the highest effective filtration step. In degree 1 they read the
  coefficients in the basis `x^j dx/y` for `0 ≤ j < g`.

The Betti numbers in degrees 0, 1 and 2 are `1, 2g, 1`. Higher cohomology
vanishes. The first Hodge step in degree 1 has dimension `g`.
The linear equivalence in the entry point reads any filtered representative
through perfect integration. Opposition and polarizability require a further
argument about the real structure.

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

* [Coordinates](../PeriodPureHyperScheme/Coordinates.lean) uses the degree-one generators
  `t, tx, …, tx^(g+1), ty` of a standard graded algebra.
  The scheme is its projective spectrum.
* [Equations](../PeriodPureHyperScheme/Equations.lean) uses the homogeneous equations to prove
  that inverting `t` and `tx^(g+1)` covers the projective spectrum.
* [Ratios](../PeriodPureHyperScheme/Ratios.lean) and [Images](../PeriodPureHyperScheme/Images.lean) compute both ratio rings
  and their intersection inside the Laurent quadratic algebra.
* [Atlas](../PeriodPureHyperScheme/Atlas.lean) constructs the two affine open immersions, checks
  their actual restriction maps, and proves smoothness on the cover.

The empty closed subscheme provides the marked part of the pair.
The Betti numbers in degrees 0, 1 and 2 are `1, 2g, 1` and vanish above
degree 2. The first Hodge step in degree 1 has rank `g`. The theorem also
transfers the computation to schemes isomorphic to this projective model.
The scope of this entry is strictness and dimensions.

</details>

<a name="periodpurehyperhodge"></a>

<details>
<summary>Polarized Hodge structures in every genus · <code>PeriodPureHyperHodge</code></summary>

[Lean source](../PeriodPureHyperHodge.lean) · [Supporting files](../PeriodPureHyperHodge/)

[`SharpPeriods.PureHyperHodge.verified`](../PeriodPureHyperHodge.lean)
proves that the canonical Hodge filtration is opposed and integrally
polarizable in every degree on two families of smooth projective complex
curves.

| Equation on the affine chart | Genus | Order used for the rotation |
| --- | --- | --- |
| `y² = x^(2g+2) + 1` | `g ≥ 0` | `2g+2` |
| `y² = x^(2g+1) + x` | `g ≥ 1` | `4g` |

The underlying schemes are the standard projective spectra in
[PeriodPureHyperScheme](#periodpurehyperscheme). The marked part
is empty. The filtration comes from Kähler form degree and the lattice from
integral singular homology. The theorem also applies to any unmarked
geometric fiber isomorphic to one of these models.

* [Scale](../PeriodPureHyperHodge/Scale.lean) and [Rotation](../PeriodPureHyperHodge/Rotation.lean) construct the regular maps
  of both polynomial charts and their overlap.
* [Action](../PeriodPureHyperHodge/Action.lean) computes the induced action on actual Betti cohomology
  by naturality of integration. If the multipliers of `x, y` are `z, a`,
  the eigenvalues on the holomorphic coordinates are `z^(j+1)/a`.
* [Criterion](../PeriodPureHyperHodge/Criterion.lean) applies the [rotation criterion](#periodpurerotation).
  It also treats degrees 0 and 2 and proves vanishing above degree 2.
* [Examples](../PeriodPureHyperHodge/Examples.lean) verifies the branch data and places all
  holomorphic eigenvalues strictly in the upper half-plane.

The general result for a reciprocal branch polynomial requires a rotation
with the indicated spectral property. The two displayed families satisfy
that property without any Hodge assumption. The polarization is a choice
of integral form obtained by averaging. No identification with the
cup-product pairing or principal polarization is asserted.

</details>

<a name="periodpurepolar"></a>

<details>
<summary>Integral cup product polarizations for curves · <code>PeriodPurePolar</code></summary>

[Lean source](../PeriodPurePolar.lean) · [Supporting files](../PeriodPurePolar/)

`SharpPeriods.PurePolar.verified` applies in every genus to every branch polynomial in `PureHyperelliptic.Data`. No symmetry of the cohomology or lattice beyond the specified reciprocal chart presentation is required. The schemes have strict form filtrations and integral polarized Hodge structures in every degree. In degree one the first step equals **all** singular period classes with local holomorphic primitives in algebraic coordinates. The actual weight-one polarization is the singular cup product evaluated on an oriented primitive second integral homology class. The result transfers along isomorphisms of schemes and to geometric fibers with empty marked subscheme.

* `Dimension` computes the scheme-theoretic smooth relative dimension from a free basis of Kähler differentials. It applies this to the two-chart hyperelliptic models.
* `Curves` constructs the signed cup form on unparameterized complex points and transports it along the integral comparison to the first cohomology of the scheme over the point. `Realized` records both the equality with the holomorphic period subspace for every algebraic conformal atlas and the exact bilinear form of the resulting Hodge structure.
* The main module gives a criterion for a smooth compact complex algebraic curve with second Betti number one. The weight-one result is equivalent to the first step having half the first Betti number as its dimension. It uses the computed dimensions and strictness of the reciprocal models to prove this result without cohomological hypotheses in that class.

Uniqueness refers to the signed cup form among the orientations making it a Riemann form. The theorem does not assert unimodularity or that every smooth projective curve admits the indicated reciprocal model.

</details>

<a name="periodpureadjunction"></a>

<details>
<summary>The Jacobian criterion and a regular generator of the canonical module · <code>PeriodPureAdjunction</code></summary>

[Lean source](../PeriodPureAdjunction.lean) · [Supporting files](../PeriodPureAdjunction/)

`SharpPeriods.PureAdjunction.verified` treats a polynomial relation in one variable over a complex algebra with a free Kähler differential generated by a single prescribed form. Over a smooth base, if the relation is a non-zero-divisor, the quotient is smooth exactly when the two partial derivatives generate its unit ideal. These are the derivative along the dual base derivation and the ordinary polynomial derivative. A monic relation satisfies the non-zero-divisor condition.

* `Field` descends the tangent vector field $f_y\partial_x-f_x\partial_y$ to the quotient.
* `Generator` uses a Bézout identity to construct its dual Kähler generator, which is regular at ramification points.
* `Smooth` and `Criterion` prove both directions of the smoothness criterion by splitting the square-zero thickening defined by the square of the relation ideal.
* `Change` differentiates a substitution and computes the pullback of the generator. If the new base derivative introduces the factor $r$, the fiber coordinate is multiplied by $w$, and the transformed relation has factor $k$, the form coefficients transform by $wr/k$.

The result is algebraic. It supplies the local form calculations used in the cohomology of curves.

</details>

<a name="periodpuremonic"></a>

<details>
<summary>Smooth monic covers of the projective line · <code>PeriodPureMonic</code></summary>

[Lean source](../PeriodPureMonic.lean) · [Supporting files](../PeriodPureMonic/)

The entry point is `SharpPeriods.PureMonic.verified`.

A `Data m d` consists of two monic equations of degree `m+1` in a second variable, with polynomial coefficients in the first variable. They agree after the substitution `(x,y) ↦ (1/x,y/x^d)` and multiplication by the indicated Laurent monomial. The weight `d` is positive.

* `Basis` computes the transition on the power basis of each quotient algebra.
* `Charts` uses the Jacobian criterion and the differential generator of `PureAdjunction` to compute the transition on one-forms.
* `Table` pairs the powers in reverse order. The two coherent rows have dimensions `(1,g)` and `(g,1)`, where `2g=m((m+1)d−2)`.

The geometric statement applies to absolute smooth separated schemes with these two affine opens, quasi-compact underlying scheme and compact space of complex points. It gives strictness, the Hodge numbers, the polarized integral Hodge structures, and the signed cup form in degree one. `PureMonicProj` constructs the corresponding projective scheme.

</details>

<a name="periodpuremonicproj"></a>

<details>
<summary>Projective models of reciprocal monic equations · <code>PeriodPureMonicProj</code></summary>

[Lean source](../PeriodPureMonicProj.lean) · [Supporting files](../PeriodPureMonicProj/)

`SharpPeriods.PureMonicProj.verified` constructs a proper standard graded Proj for every `PureMonic.Data m d`. It proves that the Jacobian condition is equivalent to smoothness and gives the integral Hodge conclusions for each smooth model. The transfer statements work for isomorphic schemes and smooth absolute fibers.

* `Coordinates` uses the sections `1,x,…,x^d,y` and constructs the coordinate algebra inside a polynomial ring over the overlap algebra.
* `Ratios` and `Images` identify the two affine coordinate algebras and their common Laurent algebra from normalized section ratios.
* `Reduction` bounds the polynomial degrees after reducing powers of the root. It compares the expansions on the two charts.
* `Polynomial` and `Cover` lift the resulting relation to the homogeneous ideal calculation. They show that the standard opens defined by the first and last powers of the coordinate cover Proj.
* `Atlas` identifies the chart maps and the actual scheme intersections.

Smoothness is the only additional hypothesis for the Hodge result on the projective model. Compactness of the space of complex points follows from `PureCompact`.

</details>

<a name="periodpureplane"></a>

<details>
<summary>Smooth projective plane curves · <code>PeriodPurePlane</code></summary>

[Lean source](../PeriodPurePlane.lean) · [Supporting files](../PeriodPurePlane/)

`SharpPeriods.PurePlane.verified` applies to every nonzero homogeneous equation of positive degree in three complex variables. It constructs the ordinary graded quotient of the polynomial ring by the principal ideal, takes its scheme Proj, and proves properness. For each smooth such scheme it proves the integral Hodge theorem in all degrees, including strictness and the signed cup polarization in degree one. The genus satisfies `2g = (deg F−1)(deg F−2)`. The same conclusions apply to isomorphic fibers and to other standard graded presentations of the coordinate algebra.

* `Homogeneous`, `Leading` and `Reciprocal` turn a form with value one at the last axis into two monic equations.
* `Ratios`, `Parameters`, `Equivalence`, `Affine`, `Overlap`, `Charts` and `Cover` identify the homogeneous localization rings, their transition maps, and the two opens covering the scheme.
* `Direction` and `Normalize` find an exterior point and change the linear generators of the same graded algebra. No restriction on the original coordinates is needed.
* `Grading` and `Equation` construct the graded quotient and the scheme. A dilation into a polynomial algebra separates the homogeneous components.

The calculation of the coherent rows is in `PureMonic`. The analytic input concerning holomorphic primitives, cup products and positivity is in `PurePolar` and its dependencies. The proof for plane curves uses no Betti rank hypothesis.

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

The differential obtained by gluing analytic branches of the logarithm of the centered coordinate has period **2πi**. Every cocycle differs from a multiple of this differential by the endpoint difference of a function on the punctured disk. This function need not be smooth or holomorphic. The coefficient of the logarithm is exactly the period divided by 2πi. The proof compares the two primitives on the two connected components of the overlap. Integrality after normalization follows by subtracting the principal logarithm and counting branch changes, using ordinary subdivision on singular edges.

</details>

<a name="periodpuremarks"></a>

<details>
<summary>Restriction across punctures · <code>PeriodPureMarks</code></summary>

[Lean source](../PeriodPureMarks.lean) · [Supporting files](../PeriodPureMarks/)

`SharpPeriods.PureMarks.verified` applies to a conformal atlas and an arbitrary finite set of points. The map from ordinary singular cohomology in degree one to that of the complement is injective. Its image is the kernel of the simultaneous meridian period evaluations. In that image, integrality is equivalent to integrality in the compactification. All evaluations of integral classes are integers. The evaluations commute with complex conjugation and are independent of the radii for a fixed atlas.

The proof uses local primitives on round disks and the calculation in [`PeriodPureMeridian`](#periodpuremeridian). At a puncture with period zero the remaining primitive is a function on the punctured disk. Its value at the center may be chosen arbitrarily at the cochain level. On ordinary disks their primitive differences are locally constant. Gluing yields an ambient cocycle, and the same construction with normalized integer-valued primitives extends integral classes. The image of the period map requires a further global argument.

</details>

<a name="periodpureresidues"></a>

<details>
<summary>The total residue · <code>PeriodPureResidues</code></summary>

[Lean source](../PeriodPureResidues.lean) · [Supporting files](../PeriodPureResidues/)

On any compact Hausdorff space with a conformal atlas, remove a finite set of points. `SharpPeriods.PureResidues.verified.total` proves that for **every ordinary singular cohomology class of degree one** on the complement, the sum of all its meridian periods is zero. Equivalently the sum of the logarithmic coefficients is zero. No assumptions about algebraicity, genus, holomorphic representatives or rationality enter the theorem.

Near each puncture a cocycle has a logarithmic term and an exact term. Subtract the angular contributions to the imaginary parts of its primitive functions. Their differences are then smooth on overlaps. Subtracting a common weighted average smooths the remaining primitives. In small, isolated coordinate disks, an explicit smooth one-form agrees with the angular differential away from the center. Its curl is nonnegative, has compact support and has strictly positive integral. The same radius is used at every mark. These one-forms join the smoothed primitives to give a global one-form. Stokes' theorem makes the sum of the real parts of the logarithmic coefficients vanish. Multiplication of the cocycle by `i` gives the imaginary parts.

</details>

<a name="periodpureindex"></a>

<details>
<summary>Integral meridian periods · <code>PeriodPureIndex</code></summary>

[Lean source](../PeriodPureIndex.lean) · [Supporting files](../PeriodPureIndex/)

`SharpPeriods.PureIndex.verified` identifies the image of the Betti lattice on the punctured surface under meridian evaluation with the **entire** subgroup of integer vectors of sum zero. Its kernel on this lattice is the image of integral cohomology of the compact surface. A smooth integral projective complex curve meets the connectedness requirement by the degree-zero comparison.

* `Log` glues the local continuous logarithms of a nonvanishing complex function. Subtraction of the coboundary of a pointwise logarithm and division by 2πi give an integral singular cocycle.
* `Order` computes the period at a puncture from a local coordinate power times a continuous unit.
* `Local` removes intermediate zeros when the powers cancel, and compares a translated coordinate with the intrinsic coordinate at its zero.
* `Pair` inserts a zero and a pole at two nearby points using a continuous cutoff. The bound on the cutoff excludes additional zeros.
* `Image` proves that the relation of being able to join two points by such functions has open and closed classes. Products and integral powers then realize every vector with sum zero.

The constructed functions only need to be continuous away from the punctures. This theorem concerns the full Betti lattice. It imposes no Hodge filtration condition on the integral lift.

</details>

<a name="periodpurevaluation"></a>

<details>
<summary>Local regularity of a meromorphic differential · <code>PeriodPureValuation</code></summary>

[Lean source](../PeriodPureValuation.lean) · [Supporting files](../PeriodPureValuation/)

`SharpPeriods.PureValuation.verified` compares algebraic and analytic regularity at a complex point of an affine chart of an algebraic curve. A jet supplies an element w generating the maximal ideal after multiplication by an element s that equals 1 at the point. The parameter data in the two affine charts of a projective curve supply such jets at every complex point.

* `Jet` finds a chart function with nonzero derivative by writing the analytic coordinate as a quotient in the given chart. The Leibniz rule expresses every differential times s² as a multiple of dw modulo w. It follows that w has a simple zero and that a differential vanishing on the tangent line is divisible by w after multiplication by s³.
* `Factors` shows how division by w lowers the order of a denominator by one. It also compares holomorphic extension with analytic divisibility of the numerator density.
* `criterion` proves the converse by induction on the finite order of the denominator. Algebraic regularity of η/q means that s′η = qm for some differential m and some s′ nonzero at the point.

The comparison takes place at complex points. The finite order assumption excludes denominators that vanish throughout a neighborhood.

</details>

<a name="periodpureresiduelift"></a>

<details>
<summary>Realization of an affine residue · <code>PeriodPureResidueLift</code></summary>

[Lean source](../PeriodPureResidueLift.lean) · [Supporting files](../PeriodPureResidueLift/)

`SharpPeriods.PureResidueLift.verified.lift` starts with a regular function $q$ on an open affine chart of a complex curve. Assume the zero set is finite and contains the prescribed point. The proof constructs an algebraic expression $`p\,dq/q`$ with residue one there and zero at all other points of the chart. It also proves finiteness of all fibers of a finite free projection to the affine line.

The local order of $q$ at the prescribed point is a positive integer. Interpolation by regular functions gives $p$ with value the reciprocal of that order at the point and zero at the other zeros. The proof allows arbitrary ramification. Holomorphic continuation at the other zeros follows from their simple expansions with zero coefficient. At this stage the expression is on one chart.

</details>

<a name="periodpureprincipal"></a>

<details>
<summary>Matching the two local expressions · <code>PeriodPurePrincipal</code></summary>

[Lean source](../PeriodPurePrincipal.lean) · [Supporting files](../PeriodPurePrincipal/)

`SharpPeriods.PurePrincipal.verified.principal` constructs a rational differential on each of two affine charts of a projected curve, with residue one at a specified point and zero at all other points. On the overlap their difference is an algebraic regular one-form. The difference is computed in the Kähler module after clearing both denominators. The analytic values agree with that calculation wherever the denominators are nonzero.

The projection coordinates $t,s$ satisfy $ts=1$ on the overlap. A pole over $t=c$ is described by the two denominators $t-c$ and $1-cs$. Powers of $s$ clear denominators from the first chart into the second. This allows interpolation of the numerator of the second logarithmic expression modulo the pole. The formulas work for $c=0$, and swapping charts handles points at infinity.

A single prescribed residue usually leaves a nonzero difference class on the overlap. [`PeriodPureThirdKind`](#periodpurethirdkind) cancels this obstruction for residue data of total sum zero.

</details>

<a name="periodpurethirdkind"></a>

<details>
<summary>Differentials of the third kind · <code>PeriodPureThirdKind</code></summary>

[Lean source](../PeriodPureThirdKind.lean) · [Supporting files](../PeriodPureThirdKind/)

`SharpPeriods.PureThirdKind.verified` proves that a prescribed tuple of simple residues on a finite subset of any smooth integral projective complex curve is realizable precisely when its sum is zero. This includes the empty subset. The theorem constructs both an algebraic presentation and an analytic atlas, and works with every such choice.

The algebraic witnesses in `AlgebraicForm` are fractions of Kähler differentials on two affine charts. They agree after clearing denominators on the overlap. The order condition is analytic. The differential extends holomorphically off the marked points and has at most simple poles there. Zeros of the auxiliary denominators away from the marks are removable.

`Obstruction` and `Criterion` use the dimension-one cokernel of the Čech difference of regular one-forms. Stokes rules out a single nonzero residue. Linear algebra then identifies the kernel of the obstruction with the zero-sum hyperplane. `Period` integrates the differential on actual singular chains and computes the periods around the punctures as the residues multiplied by 2πi. The assertion of existence does not specify a unique differential.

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

`verified.logarithmic` proves that the local condition is equivalent to integration of a differential which in a neighborhood of each mark has the form

$$\left(g(z)+\frac{c}{z-a}\right)dz$$

with $g$ holomorphic and $a$ the coordinate of the mark. Away from the marks, the pole coefficient must be zero. `density` accounts for the derivative of each change of coordinates. Every such differential integrates to an ordinary singular cocycle, unique on the complement. Its meridian period is $2\pi i c$. In particular, the analytic residues are determined by the class.

Restriction from the compactification is strict for the first Hodge step. The part of the logarithmic step with all meridian periods zero is precisely the image of the holomorphic periods of the original curve. These assertions do not presuppose the existence of a differential with prescribed residues.

</details>

<a name="periodpurepole"></a>

<details>
<summary>Changing coordinates at a puncture · <code>PeriodPurePole</code></summary>

[Lean source](../PeriodPurePole.lean) · [Supporting files](../PeriodPurePole/)

`SharpPeriods.PurePole.verified.invariance` proves that both the logarithmic Hodge step and the meridian period map are independent of the compatible conformal atlas. At a puncture the two centered coordinates differ by multiplication by a holomorphic unit. The difference of their logarithmic derivatives is holomorphic, so their primitives differ by a holomorphic function up to locally constant branch terms. This argument preserves the meridian evaluations even on classes without logarithmic representatives.

`ramification` computes the coefficient of the simple pole in $`g\,df/f`$ as the value of $g$ times the local order of $f$. `removable` starts with simple pole expansions on deleted neighborhoods and continues the differential across any remaining points with zero residue. It retains the original values wherever the differential is already holomorphic. These facts allow algebraic projection coordinates that ramify at marked points.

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

`Germs` differentiates the primitive from the actual affine integration comparison and identifies it with evaluation of the Kähler differential in analytic coordinates. `Cech` proves compatibility of the two algebraic coefficients from the total cocycle condition. Subtracting the differential of the third kind with the prescribed residues leaves a compact holomorphic period. `Fractions` adds its regular algebraic representative back. As in `PeriodPureThirdKind`, the order condition is analytic.

</details>

<a name="periodpureramified"></a>

<details>
<summary>Ramification and the period around a puncture · <code>PeriodPureRamified</code></summary>

[Lean source](../PeriodPureRamified.lean) · [Supporting files](../PeriodPureRamified/)

`SharpPeriods.PureRamified.verified` proves that an algebraic map between smooth integral projective curves carrying the source complement into the target complement respects the logarithmic Hodge filtration.

For any degree-one Betti class, the period of its pullback around a source puncture lying over a target puncture equals the original period times the local ramification index. At any source puncture mapping to an ordinary point, the pullback period is zero. The index is defined by the order of vanishing of a target coordinate in a source coordinate. The proof gives a positive finite order wherever it is needed.

`Order` changes the local logarithmic primitive by an ordinary holomorphic primitive. `Pullback` first obtains the formula for logarithmic forms and then uses the strict meridian sequence to obtain it for all classes. The algebraic morphism is assumed to be defined on the stated compactifications.

</details>

<a name="periodpureexact"></a>

<details>
<summary>Two consecutive weights · <code>PeriodPureExact</code></summary>

[Lean source](../PeriodPureExact.lean) · [Supporting files](../PeriodPureExact/)

`SharpPeriods.PureExact.verified` constructs a graded-polarized mixed Hodge structure from a short exact sequence of complex vector spaces. The two ends have polarized pure structures of consecutive weights. The middle filtration has finite bounds and induces the given Hodge filtrations on the subspace and quotient. The lattice on the first end is exactly the inverse image of the middle lattice, and that on the last end is its image.

`Flags` proves rationality and opposition with respect to conjugation over the middle lattice. `Grade` carries the two polarizations to the actual weight subspace and quotient, including evaluation formulas on representatives. There is no splitting hypothesis on the extension.

</details>

<a name="periodpureopen"></a>

<details>
<summary>Mixed Hodge structures on open curves · <code>PeriodPureOpen</code></summary>

[Lean source](../PeriodPureOpen.lean) · [Supporting files](../PeriodPureOpen/)

`SharpPeriods.PureOpen.verified` starts with any smooth integral projective complex curve and any finite set of points, possibly empty. On the actual degree-one Betti cohomology of the complement, `F` has the periods of logarithmic differentials in step one. `W` has the pullback of the compact curve in weight one. The atlas and the meridians may be chosen arbitrarily within their stated conditions. The resulting steps and meridian period map are independent of these choices. [`PeriodPureComplement`](#periodpurecomplement) identifies this cohomology with that of the open subscheme.

`Result` gives the short exact sequence over the complex numbers, strictness at every step, and the induced lattice on each grade. If the genus is g and there are m punctures, the ranks of cohomology and of step one are 2g + max(m−1, 0) and g + max(m−1, 0). The two grades are polarized integrally by the oriented cup product on the compact curve and the dot product of meridian periods. The second grade has type (1,1). The mixed flags use ordinary conjugation of integral periods.

The proof uses the geometric polarization on the compact curve, Stokes on the complement, and algebraic differentials with prescribed residues from [`PeriodPureThirdKind`](#periodpurethirdkind). This group establishes that the image lattice in the zero-sum hyperplane is full and integral. It does not compute its index. It concerns individual open curves and assumes no variation or degeneration data.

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

The first Hodge step is defined by reading logarithmic integrating cocycles on relative cycles. It projects isomorphically onto the first step for the unmarked open curve. The new weight-zero classes are differences of values at the endpoints. Weight one is the inverse image of the compact classes. Every grade admits an integral polarization. In weights one and two the forms are exactly the oriented compact cup product and the dot product of meridian periods, evaluated after projection. `Maps` treats commutative squares with holomorphic maps of compact surfaces and continuous maps of relative pairs.

</details>

<a name="periodpurelogorder"></a>

<details>
<summary>Algebraic logarithmic forms and relative periods · <code>PeriodPureLogOrder</code></summary>

[Lean source](../PeriodPureLogOrder.lean) · [Supporting files](../PeriodPureLogOrder/)

`SharpPeriods.PureLogOrder.verified` identifies the first Hodge step of a marked smooth open curve using algebraic pole conditions. The ambient curve is smooth, integral and projective over ℂ. The test applies to every presentation in [`PeriodPureThirdKind`](#periodpurethirdkind).

* `Divisor` tests a fraction η/q at a character v of the chart ring. For a local parameter w, the test requires η/q − c dw/w to be regular after clearing denominators by a multiplier nonzero at v. It is equivalent to an at most simple pole of residue c. `Residues` includes existence of a jet at each character, the test for every jet, and equivalence of vanishing residue with algebraic regularity.
* `Section` imposes these algebraic conditions on two fractions and checks their compatibility across the overlap. Each such pair defines a logarithmic form. If the specified residues vanish outside the punctures, a pair exists precisely when the sum of those residues is zero.
* `periods` tests the class by integration against actual relative cycles. The integral condition uses holomorphic primitives off the punctures, with no additional analytic pole hypothesis. The resulting classes are exactly F¹, and the coefficients c are the puncture periods divided by 2πi.

The local algebraic tests quantify over complex points in the two charts and use fractions whose denominator has only finitely many zeros there.

</details>

<a name="periodpurepunctured"></a>

<details>
<summary>Marked smooth open curves · <code>PeriodPurePunctured</code></summary>

[Lean source](../PeriodPurePunctured.lean) · [Supporting files](../PeriodPurePunctured/)

For a smooth integral projective curve over ℂ, remove any finite set of points and mark any finite subset of the complement. `SharpPeriods.PurePunctured.verified` supplies a graded-polarizable mixed Hodge structure on the actual degree-one relative Betti group of the open scheme. Both sets may be empty. Every class in the first step is the integral over relative cycles of an algebraic differential with at most simple analytic poles at the omitted points. Its residues are the absolute meridian periods divided by 2πi.

`Compactification` also allows any open immersion into a smooth integral projective curve with the given complement on complex points. `Period` proves strict functoriality whenever a morphism of marked open curves extends to a morphism of the stated compactifications. A common extension of the identity gives equality of the mixed structures. This group concerns individual schemes and does not make claims about variation in a family.

</details>

<a name="periodpurepairlattice"></a>

<details>
<summary>Relative integral periods · <code>PeriodPurePairLattice</code></summary>

[Lean source](../PeriodPurePairLattice.lean) · [Supporting files](../PeriodPurePairLattice/)

`SharpPeriods.PurePairLattice.verified` computes the rank of relative H¹ and proves that its Betti lattice realizes every integer vector of puncture periods with sum zero.

* `Integral` proves in arbitrary degree that the Betti lattice of a pair consists exactly of the classes represented by integer-valued relative singular cocycles. In degree one, every ordinary closed cochain vanishes on constant simplices, so forgetting a discrete marking maps the integral lattice onto the ordinary lattice.
* `Joined` shows that deletion of finitely many points preserves path connectedness of the curve. For a nonempty relative marking, paths from a chosen mark to all other marks give independent coordinates on the kernel of forgetting the marks.
* `curve` combines these results with the compact curve calculation and integral meridian theorem. For genus g, d punctures and m relative marks, the first relative Betti number is 2g + max(d − 1, 0) + max(m − 1, 0).

</details>

<a name="periodpurehigher"></a>

<details>
<summary>Higher Betti groups of a punctured curve · <code>PeriodPureHigher</code></summary>

[Lean source](../PeriodPureHigher.lean) · [Supporting files](../PeriodPureHigher/)

`SharpPeriods.PureHigher.verified` proves surjectivity of restriction in degrees at least two across any finite set of points on a regular Hausdorff conformal surface. In the compact case, puncturing at a single point kills a nonzero class in degree two. For a compact curve with second Betti number one, any nonempty set of punctures consequently leaves zero degree-two cohomology.

`Subdivision` completes cocycles defined on small simplices. `Union` gives the primitive and extension arguments for an open cover by two sets. `Disk` splits a punctured disk into two slit domains with two convex half-disks as overlap components. `Obstruction` uses the logarithmic meridian cocycle to construct a global two-class. If it were exact, the resulting primitive would give a closed one-class with a single nonzero meridian period, contradicting Stokes.

</details>

<a name="periodpureall"></a>

<details>
<summary>All degrees and all morphisms of marked smooth open curves · <code>PeriodPureAll</code></summary>

[Lean source](../PeriodPureAll.lean) · [Supporting files](../PeriodPureAll/)

`SharpPeriods.PureAll.verified` gives a canonical effective mixed Hodge structure with integral graded polarizations in every relative cohomological degree for every closed algebraic marking of a curve with a smooth integral projective compactification. The marking on complex points is finite or the entire curve. `PurePunctured.complement` supplies the compactification for the complement of any finite subset of a smooth integral projective curve.

`Degrees` uses the logarithmic period construction of [`PeriodPurePunctured`](#periodpurepunctured) in degree one. Degree zero has type (0,0). Degree two has type (1,1) and vanishes when any points are removed. All higher degrees vanish. `Marking` extends every morphism of the open schemes uniquely between their compactifications by [`PeriodDeligneProperExtension`](deligne.md#perioddeligneproperextension). The mixed structure is independent of the compactification, and every map carrying the marked locus into the marked locus induces a strict morphism of mixed Hodge structures. For finite markings use the methods `mixed`, `effective`, `graded`, `functorial` and `agrees_mixed`. For arbitrary closed algebraic markings use `relative`, `marking`, `all_maps` and `relative_independent`.

The construction does not assert existence of a compactification of an arbitrary scheme or the variation of these structures in a family.

</details>

<a name="periodpurecompactpair"></a>

<details>
<summary>Agreement for a marked projective curve · <code>PeriodPureCompactPair</code></summary>

[Lean source](../PeriodPureCompactPair.lean) · [Supporting files](../PeriodPureCompactPair/)

`SharpPeriods.PureCompactPair.verified` identifies the mixed structures on every relative Betti group of a smooth integral projective complex curve with finitely many marked points.

* `Lifts` pulls the analytic primitive on an algebraic sheet through the coordinate functions of the curve atlas. The actual singular cocycle representing the first relative Čech step then belongs to the logarithmic Hodge step of the identity compactification.
* In degree one the weight-zero term is the kernel of forgetting the marks. The meridian space of the identity compactification is zero. Above the first Hodge step, vanishing follows from the absolute flag and the effective structure on the kernel.
* In degree two, the map forgetting the marks is injective and the second Hodge step vanishes. Degree zero has type (0,0), and higher degrees vanish. Strictness of morphisms of mixed Hodge structures gives equality.

`agrees` compares any compactification to the construction from the finite set of points. `scheme` and `original` identify the mixed structure and its Hodge filtration for a pure closed marking with finite image on complex points.

</details>

<a name="periodpureexcised"></a>

<details>
<summary>Relative pullback along a curve compactification · <code>PeriodPureExcised</code></summary>

[Lean source](../PeriodPureExcised.lean) · [Supporting files](../PeriodPureExcised/)

`SharpPeriods.PureExcised.verified` treats a smooth open curve with a smooth projective compactification. A finite marking on the compact curve contains the image of an arbitrary finite marking on the open curve.

The image of the relative pullback in degree one is exactly the first weight step of the open curve. Pullback is onto in all higher degrees. Removing at most one point makes the degree-one pullback onto as well. If the two finite markings then agree exactly, it is an isomorphism in degree one.

`Ambient` lifts an absolute class and corrects the relative error by extending a function of endpoints from the open curve. The [main module](../PeriodPureExcised.lean) identifies the image by the residue criterion and proves the isomorphism by the dimensions of the two relative groups.

</details>

## Duality with the marked compactification

For a smooth integral projective curve and a finite set of points, [pair relative classes with classes on the complement](#periodpurelink). The [cup duality theorem](#periodpurelinkdual) is perfect over the complex numbers and identifies the filtrations by annihilators. The [integrality statement](#periodpurelinkintegral) concerns values on the lattices.

<a name="periodpurelink"></a>

<details>
<summary>Relative cup product with the complement · <code>PeriodPureLink</code></summary>

[Lean source](../PeriodPureLink.lean) · [Supporting files](../PeriodPureLink/)

`SharpPeriods.PureLink.verified` constructs the pairing from H¹(X,D) × H¹(X∖D) to H²(X) for a finite set D on a complex curve. It also proves a topological naturality theorem for arbitrary pairs carrying representatives of this product.

* `Local` identifies the relative coboundaries as endpoint differences of functions vanishing on D. Repeated subdivision extends locally closed cochains to global singular cocycles with the same local values.
* `Product` uses a relative representative f vanishing near D. The Alexander–Whitney product of f with any representative of the open class is locally closed on X. Changing either representative changes the resulting global cocycle by a coboundary.
* `Pairing` proves bilinearity and agreement with ordinary cup product on classes restricted from X. A commuting square of a map of pairs and a map of their open complements pulls back the product.
* `curve` verifies the support condition on a curve by subtracting the normalized local primitive of f in disks about the marks. This operation preserves integer values.

The construction takes values in the actual second Betti group. It does not select a generator or choose an identification with the scalar field.

</details>

<a name="periodpurelinkendpoint"></a>

<details>
<summary>Endpoint classes and the compact part · <code>PeriodPureLinkEndpoint</code></summary>

[Lean source](../PeriodPureLinkEndpoint.lean) · [Supporting files](../PeriodPureLinkEndpoint/)

`SharpPeriods.PureLinkEndpoint.verified` identifies the annihilator of the kernel of H¹(X,D) → H¹(X) under the pairing with H¹(X∖D). It is precisely the image of H¹(X) in H¹(X∖D).

* `Balance` replaces an endpoint function a by one that is constant near each mark. If the cup of its endpoint difference with an open class v vanishes, a global primitive of the product exists. Subtracting the product of a with a cocycle for v gives a locally closed cochain on the complement. Its meridian at each mark x is −a(x) times the meridian of v.
* The residue theorem on the compact curve therefore forces the weighted sum to vanish. Testing the characteristic functions of individual marks shows that any annihilating class has all meridians zero. It extends over the marking by the restriction exact sequence.
* Conversely, the cup with a compact class factors through the forgetful map on the relative group, so it vanishes on endpoint differences.

</details>

<a name="periodpurelinkhodge"></a>

<details>
<summary>Isotropy of the relative and logarithmic Hodge steps · <code>PeriodPureLinkHodge</code></summary>

[Lean source](../PeriodPureLinkHodge.lean) · [Supporting files](../PeriodPureLinkHodge/)

`SharpPeriods.PureLinkHodge.verified` proves vanishing of the relative cup product when the relative class on the compact curve is represented by holomorphic primitives and the class on the open curve belongs to the logarithmic Hodge step.

* `Primitive` normalizes each holomorphic primitive p to vanish at its center. Multiplication by p cancels a possible simple pole of the logarithmic differential η there. The resulting local form admits a holomorphic primitive l. On an overlap the difference of two choices of l has differential equal to η times the constant difference of the choices of p.
* `isotropic` subtracts a relative coboundary so that the compact cocycle vanishes near the marking. On each local chart it constructs a singular one-cochain from the adjusted p, the open cocycle, and the endpoint difference of l. Its coboundary is the cup product locally. The overlap identity and a finite covering glue these cochains at the level of germs, proving that the global two-class vanishes.

</details>

<a name="periodpurelinkintegral"></a>

<details>
<summary>Integral relative cup product · <code>PeriodPureLinkIntegral</code></summary>

[Lean source](../PeriodPureLinkIntegral.lean) · [Supporting files](../PeriodPureLinkIntegral/)

`SharpPeriods.PureLinkIntegral.verified` proves that pairing integral relative and open classes gives an integral two-class of the compact curve.

* `Subdivision` checks integrality of the mesh of a simplex by its recursive coning and face formula. Iterating the subdivision of any integral chain preserves the integrality of its evaluations against an integer-valued cochain.
* `lattice_of_local` applies this in arbitrary positive degree. A closed cochain locally agreeing with a possibly nonclosed integer-valued cochain belongs to the Betti lattice.
* `pairs` applies the criterion to the Alexander–Whitney product. The relative cochain can be chosen integer-valued and zero near the finite marking. The open cochain can be extended by zero on simplices leaving the complement.

The result gives integrality of the pairing. It does not assert that its determinant in lattice bases is a unit.

</details>

<a name="periodpurelinkdual"></a>

<details>
<summary>Cup duality for the open curve and its marked compactification · <code>PeriodPureLinkDual</code></summary>

[Lean source](../PeriodPureLinkDual.lean) · [Supporting files](../PeriodPureLinkDual/)

`SharpPeriods.PureLinkDual.verified` identifies H¹(U,ℂ) with the dual of H¹(X,D,ℂ) for a smooth integral open curve with smooth projective compactification X and puncture set D. The identification is evaluation of the relative cup product on an oriented primitive integral two-cycle. Such a cycle exists, and the theorem holds for each choice.

* `Algebra` proves nondegeneracy of the Riemann form and the dimension criterion for equality with a dual annihilator.
* `Perfect` tests an open class first against the endpoints and then against compact cohomology. The first test forces extension over D. The second forces the extended class to be zero. The two first Betti groups have the same dimension.
* `Filtrations` uses the actual Čech representatives and logarithmic isotropy. The two first Hodge steps have complementary dimensions, and the compact part annihilates the endpoint space.
* `actual` transports the duality to the Betti group of the given algebraic open curve. Its Wⱼ is the annihilator of W₁₋ⱼ on the relative group, and Fᵖ is the annihilator of F²⁻ᵖ. These are the filtrations of the dual twisted by ℚ(−1).

The pairing takes integer values on the two Betti lattices. The perfectness theorem is over ℂ. It does not prove integral unimodularity.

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

[Logarithm](../PeriodPathCocycles/Logarithm.lean) and [Period](../PeriodPathCocycles/Period.lean) construct the
cocycle of a nonvanishing complex function. A continuous logarithm
exists along the interval and on a triangle. Its endpoint difference
is independent of the logarithm and has integral winding on loops.

The closed declaration is `SharpPeriods.PathCocycles.verified`.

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

[Generate](../PeriodPathHomology/Generate.lean) proves a generation test. If every closed
relative path period in any abelian group which vanishes on the
designated paths has a primitive zero at every marked point, then
those paths generate relative homology. The proof uses a quotient of
the actual chain module, so it also detects integral torsion.

The closed declaration is `SharpPeriods.PathHomology.verified`.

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

[Exceptional](../PeriodPathIntegral/Exceptional.lean) proves finiteness of the exceptional
set using almost-everywhere analyticity and cylindrical decomposition.
[Velocity](../PeriodPathIntegral/Velocity.lean) proves integrability from bounds on the
absolute Jacobian minors. The velocity can be unbounded. [Formula](../PeriodPathIntegral/Formula.lean)
uses the fundamental theorem of calculus for a continuous primitive
with derivative off a countable set.

The closed declaration is `SharpPeriods.PathIntegral.verified`.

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

For an isolated pole use two star-convex slit charts. Their overlap
has two sides. [Bridge](../PeriodPuncturePeriods/Bridge.lean) shows that the difference of the
local primitives agrees on both sides when the circle period is zero.
[Gap](../PeriodPuncturePeriods/Gap.lean) separates two poles by a strip containing none of the
poles. [Primitive](../PeriodPuncturePeriods/Primitive.lean) inducts on the number of poles
inside an open convex region.

The closed declaration is `SharpPeriods.PuncturePeriods.verified`.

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

[Forms](../PeriodMarkedLine/Forms.lean) constructs the relative constants and the
logarithmic classes of the coordinate differences.
[Matrix](../PeriodMarkedLine/Matrix.lean) computes their periods. The diagonal blocks
are the identity and $2\pi i$ times the identity. The remaining
block consists of logarithms of
$(b_j-a_i)/(b_0-a_i)$ determined by the paths. Changing paths
changes each logarithm by an integral multiple of $2\pi i$.
[Normalized](../PeriodMarkedLine/Normalized.lean) gives the dual integral basis.

The closed declaration is `SharpPeriods.MarkedLine.verified`.

</details>

<a name="periodmarkedmotion"></a>

<details>
<summary>Transport for moving marked lines · <code>PeriodMarkedMotion</code></summary>

[Lean source](../PeriodMarkedMotion.lean) · [Supporting files](../PeriodMarkedMotion/)

[Theorem.lean](../PeriodMarkedMotion/Theorem.lean) gives the grouped target `SharpPeriods.MarkedMotion.verified`. The base is any topological space. All finite poles and marks are ordered, continuous and distinct at every fiber. Infinity is also removed.

[Product.lean](../PeriodMarkedMotion/Product.lean) constructs local products for the actual pair. [Class.lean](../PeriodMarkedMotion/Class.lean) and [Path.lean](../PeriodMarkedMotion/Path.lean) work on the whole pullback of the pair along an interval. Restriction of a single relative cohomology class computes the transport, including the sign. The classes from the marks are horizontal. A logarithmic class changes by subtracting the periods of the ratios of marked differences times the corresponding marked classes. This is the inverse dual of cycle transport.

[Logs.lean](../PeriodMarkedMotion/Logs.lean) computes integral changes of Betti basis. Any continuous logarithms of the ratios give a frame of horizontal sections on any pullback of the base. No product coordinates are required as input.

</details>

<a name="periodmarkedscheme"></a>

<details>
<summary>Scheme pairs of moving marked lines · <code>PeriodMarkedScheme</code></summary>

[Lean source](../PeriodMarkedScheme.lean) · [Supporting files](../PeriodMarkedScheme/)

The grouped target is [`SharpPeriods.MarkedScheme.verified`](../PeriodMarkedScheme/Theorem.lean). The input is a family of ordered marks and finite poles over a complex algebra. Differences of distinct sections are units.

[Boundary.lean](../PeriodMarkedScheme/Boundary.lean) and [Joint.lean](../PeriodMarkedScheme/Joint.lean) identify the actual scheme pair with the moving marked line by a jointly continuous homeomorphism, using the affine coordinate and the localization at the product of the pole factors. The boundary is a closed immersion. The pair admits local products on the whole base.

Over a smooth affine base, [Pair.lean](../PeriodMarkedScheme/Pair.lean) constructs a geometric pair in the language of Theorem 1.1. Its weight steps are parallel and defined over the integral Betti lattice. [C2.lean](../PeriodMarkedScheme/C2.lean) identifies the unique relative monodromy filtration on the rational derived-image stalk and on complex singular cohomology. This holds for every loop, whether or not it comes from a boundary disc.

</details>

<a name="periodmarkedvariation"></a>

<details>
<summary>A geometric graded-polarizable mixed Tate system · <code>PeriodMarkedVariation</code></summary>

[Lean source](../PeriodMarkedVariation.lean) · [Supporting files](../PeriodMarkedVariation/)

The grouped target is [`SharpPeriods.MarkedVariation.verified`](../PeriodMarkedVariation/Theorem.lean). The base is a smooth complex affine scheme, the fibers are punctured affine lines relative to a nonempty finite set of marks, and the labeled sections have invertible pairwise differences.

[Intrinsic.lean](../PeriodMarkedVariation/Intrinsic.lean) and [Integration.lean](../PeriodMarkedVariation/Integration.lean) put the fiberwise Deligne filtrations on the actual Betti sheaf. The weight-zero part annihilates all absolute loops. The first Hodge step is spanned by logarithms of regular units. The frame agrees with integration of the full algebraic two-node de Rham complex. [System.lean](../PeriodMarkedVariation/System.lean) constructs the parallel rational graded polarizations. [Arithmetic.lean](../PeriodMarkedVariation/Arithmetic.lean) identifies exactly when the Hodge step is rational. All the ratios of marked differences must be roots of unity.

The filtrations have intrinsic descriptions. The polarizations on their grades involve a choice. The constructions here apply in relative degree one.

</details>

<a name="periodmarkeddisc"></a>

<details>
<summary>Limit of the logarithmic Hodge step · <code>PeriodMarkedDisc</code></summary>

[Lean source](../PeriodMarkedDisc.lean) · [Supporting files](../PeriodMarkedDisc/)

The grouped target is [`SharpPeriods.MarkedDisc.verified`](../PeriodMarkedDisc/Theorem.lean). Write each marked ratio as $z^a\exp h(z)$ on a small disc. [Euler.lean](../PeriodMarkedDisc/Euler.lean) identifies the holomorphic Euler logarithmic derivative with the fraction-field expression and its residue with the integer $a$.

[Monodromy.lean](../PeriodMarkedDisc/Monodromy.lean) computes actual transport on the exponential cover and the log of the positive turn. [Limit.lean](../PeriodMarkedDisc/Limit.lean) moves the logarithmic step back to a reference fiber, removes the exponential of the monodromy logarithm and gives holomorphic graph coordinates at zero. [Canonical.lean](../PeriodMarkedDisc/Canonical.lean) proves that these coordinates are independent of all choices of local logarithms for a fixed lifted reference point. The limiting step still complements the span of the marks.

[Kummer.lean](../PeriodMarkedDisc/Kummer.lean) treats the punctured line with marks $1,z$ as $z\to0$ and proves non-splitting on every finite power cover.

</details>

<a name="periodmarkedlimit"></a>

<details>
<summary>Limiting mixed Hodge structures for a moving marked line · <code>PeriodMarkedLimit</code></summary>

[Lean source](../PeriodMarkedLimit.lean) · [Supporting files](../PeriodMarkedLimit/)

[The checked result](../PeriodMarkedLimit/Theorem.lean) applies to every meromorphic punctured disc in the base of the scheme pair. On sufficiently small discs, each marked ratio is a power of the parameter times a nonvanishing holomorphic factor. In a reference Betti stalk, removing the actual monodromy gives a holomorphic family of Hodge graphs. Its value at zero gives a mixed Hodge structure. The relative weight filtration equals the original weight filtration. The monodromy logarithm lowers weights by two and Hodge indices by one.

[Structure](../PeriodMarkedLimit/Structure.lean) proves independence of the logarithm branches and compatibility with change of reference stalk by transport on the universal cover. [Leading](../PeriodMarkedLimit/Leading.lean) proves that the limit splits over the rationals exactly when every leading coefficient of the marked ratios is a root of unity. These coefficients and the limit refer to the chosen disc parameter. A change of tangent direction can change the coefficients. The underlying period pairing uses integral relative cycles of the actual fiber.

</details>

<a name="periodmarkedweights"></a>

<details>
<summary>Monodromy weights of the marked-line variation · <code>PeriodMarkedWeights</code></summary>

[Lean source](../PeriodMarkedWeights.lean) · [Supporting files](../PeriodMarkedWeights/)

The grouped target is [`SharpPeriods.MarkedWeights.verified`](../PeriodMarkedWeights/Theorem.lean). The middle weight step is the span of the integral classes from the marked points. Every graph obtained by a logarithmic correction of the forms complements this step, and its coefficients are unique. The uncorrected step is the span of the logarithmic classes.

[Operator.lean](../PeriodMarkedWeights/Operator.lean) computes the monodromy logarithm from actual singular cohomology transport. It is the difference from the identity and its square is zero. [Relative.lean](../PeriodMarkedWeights/Relative.lean) identifies the relative monodromy filtration, centered at 0 and 2, with the weight filtration indexed by the integers. A nonzero period matrix rules out an equivariant splitting on every finite power cover.

</details>

<a name="periodmarkedlattice"></a>

<details>
<summary>Canonical lattice and the two boundary conditions for a logarithmic frame · <code>PeriodMarkedLattice</code></summary>

[Lean source](../PeriodMarkedLattice.lean) · [Supporting files](../PeriodMarkedLattice/)

[Theorem.lean](../PeriodMarkedLattice/Theorem.lean) assembles `SharpPeriods.MarkedLattice.verified`. [Strict.lean](../PeriodMarkedLattice/Strict.lean) gives a general sufficient condition for freeness of the two successive graded quotients. A logarithmic basis with nilpotent residue must be adapted to both flags. Its coordinate projections are only required to preserve the lattice and Hodge steps. They need not be horizontal.

[Geometric.lean](../PeriodMarkedLattice/Geometric.lean) computes the actual Gauss–Manin matrix of the two-node algebraic de Rham complex of a punctured line relative to ordered marks. On every meromorphic field point it has just one possibly nonzero block of Euler logarithmic derivatives of units. [Euler.lean](../PeriodMarkedLattice/Euler.lean) proves that the original lattice is the unique lattice with nilpotent residue, that the double graded quotients are free there and that every holomorphic change of disc parameter passes the same test.

[Comparison.lean](../PeriodMarkedLattice/Comparison.lean) identifies the weight and Hodge steps in singular cohomology. The log of the positive turn is minus $2\pi i$ times the residue acting on rows. The relative monodromy filtration exists even without a horizontal splitting.

</details>

<a name="periodmarkedadmissibility"></a>

<details>
<summary>A geometric family with canonical admissible mixed filtrations · <code>PeriodMarkedAdmissibility</code></summary>

[Lean source](../PeriodMarkedAdmissibility.lean) · [Supporting files](../PeriodMarkedAdmissibility/)

[The theorem](../PeriodMarkedAdmissibility/Theorem.lean) starts with labeled poles and a nonempty set of labeled marks, all disjoint sections of the affine line over any smooth complex affine base. Infinity is punctured. In relative degree one it constructs the graded-polarizable variation by integration, realizes both flags uniquely as subsheaves of the canonical regular left module, and proves the two boundary conditions on every meromorphic arc. The results hold for every regular realization and shift. Disjointness is required only on the base. The sections may coalesce or escape to infinity at the boundary.

The weight-zero classes annihilate absolute cycles. The upper Hodge step consists of periods of logarithmic forms. The algebraic graded comparison uses these specified intrinsic steps. [Frame](../PeriodMarkedAdmissibility/Frame.lean) verifies the exact logarithmic transport law on the scheme pair. [Steps](../PeriodMarkedAdmissibility/Steps.lean) identifies both filtrations with coordinate spaces of that frame. [Variation](../PeriodMarkedAdmissibility/Variation.lean) proves local freeness of the double grades in the Deligne extension and existence of the relative monodromy filtration. The latter equals the weight filtration even for loops away from the boundary.

There is no Hodge, admissibility, or comparison hypothesis here. The theorem concerns this family on the smooth base. It does not identify the output of Saito's mixed direct-image functors on arbitrary pairs.

</details>

## Moving marks on projective curves

On a fixed projective curve, [endpoint integrals](#periodcompacthodge) control degree one even when marks meet in the limit. For a family, check whether [base change makes the ambient curves constant](#periodisotrivialcurves). A different [criterion using fiberwise symmetries](#periodsymmetricfamilies) applies to some varying curves.

<a name="periodintrinsicfibers"></a>

<details>
<summary>Intrinsic structures on a finite marked pure fiber · <code>PeriodIntrinsicFibers</code></summary>

[Lean source](../PeriodIntrinsicFibers.lean) · [Supporting files](../PeriodIntrinsicFibers/)

[Theorem](../PeriodIntrinsicFibers/Theorem.lean) collects functoriality, uniqueness, the product case and descent. A [chart](../PeriodIntrinsicFibers/Chart.lean) consists of an algebraic isomorphism to an ambient scheme with pure absolute cohomology and a finite marking on complex points. The relative mixed structure comes from the filtered cone of restriction. [Naturality](../PeriodIntrinsicFibers/Natural.lean) for any algebraic map of marked spaces implies independence of the chart and [compatibility](../PeriodIntrinsicFibers/Change.lean) with the Betti base-change maps.

[Graphs](../PeriodIntrinsicFibers/Graphs.lean) identifies the product calculation with this intrinsic construction. [Surjection](../PeriodIntrinsicFibers/Surjection.lean) descends existence of the structures, their graded-polarized variation and both boundary tests from a proper étale cover of a stable smooth family. `Good` uses the weight range of a finitely marked projective curve. Existence of charts for every algebraic pair is outside the statement.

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

`Extension` applies the valuative criterion over the ring of convergent germs and compares the resulting analytic curve with the original meromorphic one in affine charts. `Analytic` constructs the potentials in local smooth coordinates.

</details>

<a name="periodcompactrows"></a>

<details>
<summary>Regular columns and boundary values · <code>PeriodCompactRows</code></summary>

[Lean source](../PeriodCompactRows.lean) · [Supporting files](../PeriodCompactRows/)

`SharpPeriods.CompactRows.verified` treats a stable family of pairs mapping to a fixed smooth proper space with moving algebraic labels. It proves that each endpoint column and each relative lift of a closed analytic degree-one cocycle is an algebraic section in every regular realization. The proof applies to smooth universally closed targets with Hausdorff analytification.

In horizontal coordinates the lift extends holomorphically across every meromorphic disc and is constant modulo the endpoint space. Its limiting value is unique and belongs to the specialization of every algebraic subbundle containing the section. This holds for every ramification and every normalized residue interval containing zero. The proof derives the invariant directions from the primitive formula and shows the logarithmic residue annihilates them.

</details>

<a name="periodcompactlimits"></a>

<details>
<summary>Both tests for variations generated by moving endpoint integrals · <code>PeriodCompactLimits</code></summary>

[Lean source](../PeriodCompactLimits.lean) · [Supporting files](../PeriodCompactLimits/)

`SharpPeriods.CompactLimits.verified` treats effective mixed structures of weights zero and one on the actual local systems of any stable pair. Weight zero must be the space of horizontal endpoint columns. The first Hodge step must be generated by finitely many regular sections extending in horizontal coordinates on discs, constant there modulo the endpoint space.

All local monodromies are trivial. The proof uses rational transport and opposedness in weight one to pass from the generators to the whole space. The Hodge generators retain their span modulo the limiting endpoint space. Upper semicontinuity and a dimension count force all intersections to retain their ranks. Both boundary tests follow for every realization of the mixed structure. Independent generators also give the algebraic and transverse bifiltration on the entire smooth stratum.

</details>

<a name="periodcompacthodge"></a>

<details>
<summary>The intrinsic first Hodge step and moving marks · <code>PeriodCompactHodge</code></summary>

[Lean source](../PeriodCompactHodge.lean) · [Supporting files](../PeriodCompactHodge/)

`SharpPeriods.CompactHodge.verified` constructs the degree-one variation on an actual stable pair mapping to a fixed smooth integral projective curve of arbitrary genus with any finite number of distinct moving algebraic marks. The comparison need only induce an isomorphism on relative integral homology in degree one. The theorem imposes no hypothesis on the Hodge numbers, polarizations or boundary tests. It also applies in arbitrary dimension when the fixed ambient scheme has the ordinary pure comparison, compact analytification, universal closedness and an absolute degree-one polarization.

Forgetting the marks gives an isomorphism on the first Hodge step. A single closed analytic singular cocycle represents all relative lifts of each absolute Hodge class. A basis gives algebraic sections throughout the stratum. Weight zero is the endpoint space and the weight-one quotient is the constant absolute system. Polarizations are transported on these two grades. The mixed system satisfies both tests on every meromorphic disc, with identity local monodromy, even when marked points meet in the limit. Transport around general loops in the base can still add an endpoint class.

</details>

<a name="periodprojectivemotion"></a>

<details>
<summary>A fixed projective curve with moving algebraic points · <code>PeriodProjectiveMotion</code></summary>

[Lean source](../PeriodProjectiveMotion.lean) · [Supporting files](../PeriodProjectiveMotion/)

`SharpPeriods.ProjectiveMotion.verified` constructs the degree-wise regular mixed comparison and proves both boundary tests for the product of a smooth quasi-compact complex base with any smooth integral projective curve. The relative part is the closed union of the graphs of any finite list of morphisms from the base to the curve, pointwise distinct on the base. It also works for every closed subscheme with that same complex locus, including thickenings. The empty list gives absolute cohomology.

No refinement of the smooth base is needed. Stability, comparison of the singular fibers, purity of the ambient curve, the relative Hodge and weight flags, parallel integral graded polarizations, Griffiths transversality and admissibility are conclusions. The mixed part in degree one uses the endpoint kernels and the canonical absolute Hodge basis from [CompactHodge](#periodcompacthodge). The other degrees are pure with dimension at most one. The theorem imposes no disjointness condition on the limiting points. The ambient curve in this theorem is constant.

</details>

<a name="periodorderedmarks"></a>

<details>
<summary>Ordering the sheets of a finite étale scheme · <code>PeriodOrderedMarks</code></summary>

[Lean source](../PeriodOrderedMarks.lean) · [Supporting files](../PeriodOrderedMarks/)

For a finite étale morphism over a complex scheme locally of finite type, [Theorem](../PeriodOrderedMarks/Theorem.lean) constructs a family of finite étale maps covering every scheme point. Each carries precisely the labelled lifts of every complex point of the marking. A constant fiber size gives one surjective finite étale map.

[Tuple](../PeriodOrderedMarks/Tuple.lean) constructs the fiber powers. [Sections](../PeriodOrderedMarks/Sections.lean) removes collisions and extra sheets by open and closed conditions. [Values](../PeriodOrderedMarks/Values.lean) uses closed points to identify the valid locus, including the case of an empty fiber. [Cover](../PeriodOrderedMarks/Cover.lean) proves the lifts are algebraic and exhaust each complex fiber exactly once.

</details>

<a name="periodisotrivialcurves"></a>

<details>
<summary>Isotrivial projective curve families with finite étale markings · <code>PeriodIsotrivialCurves</code></summary>

[Lean source](../PeriodIsotrivialCurves.lean) · [Supporting files](../PeriodIsotrivialCurves/)

[Theorem](../PeriodIsotrivialCurves/Theorem.lean) proves three geometric boundary comparisons. A stable product with a smooth integral projective complex curve and a finite étale marking of constant fiber size has the intrinsic admissible variation over the whole smooth base. There is no choice of labels. A smooth separated family of curves that is locally a product on jointly surjective smooth quasi-compact base changes has both tests on simultaneous algebraic strata through any specified degree. The ambient curves can differ between charts.

[Dense](../PeriodIsotrivialCurves/Dense.lean) only requires product charts covering a dense open in a smooth stratum if the intrinsic variation has already been realized. The conclusion covers discs outside that open. [Local](../PeriodIsotrivialCurves/Local.lean) proves that the full covering condition persists under arbitrary base change. [Fiber](../PeriodIsotrivialCurves/Fiber.lean) derives projectivity and integrality on the original fibers and [Stratum](../PeriodIsotrivialCurves/Stratum.lean) compares the canonical fiberwise structures with the actual Gauss–Manin realization.

The proofs use the [scheme of orderings](#periodorderedmarks), [intrinsic comparison](#periodintrinsicfibers), [marked product calculation](#periodprojectivemotion) and [boundary descent](hodge.md#periodsaitodescent). The product hypotheses concern the ambient family. The marked points may move.

</details>

<a name="periodsymmetricfamilies"></a>

<details>
<summary>Varying projective curves with independent fiberwise symmetries · <code>PeriodSymmetricFamilies</code></summary>

[Lean source](../PeriodSymmetricFamilies.lean) · [Supporting files](../PeriodSymmetricFamilies/)

[Theorem](../PeriodSymmetricFamilies/Theorem.lean) constructs the graded-polarized variation and proves both boundary tests on a finite simultaneous partition through any given degree. The base is affine of finite type over ℂ. The separated family is smooth of relative dimension one with integral projective fibers, and the marked complex set in each fiber is finite.

In each fiber it suffices to have at most one marked point, zero absolute first cohomology, or an algebraic endomorphism fixing the marks and having no fixed vectors in the absolute image of relative first cohomology. The choice can vary independently at every point. No isotriviality is required. [Partition](../PeriodSymmetricFamilies/Partition.lean) also treats singular families with a simultaneous finite modification satisfying the criterion at the enlarged marking.

More generally [Transplant](../PeriodSymmetricFamilies/Transplant.lean) transfers pointwise rational splitting to the actual restricted Betti systems in any degree. The inputs to the geometric criterion contain no limiting or horizontal structures. The proof combines [splitting by a symmetry](hodge.md#periodsplitsymmetry), [horizontal rigidity](hodge.md#periodsaitosplit) and [reduction of the marking](deligne.md#perioddelignereducedsystems).

</details>

## Moving punctures and the dual variation

With no relative marks on the open curve, the [pairing with the marked compact curve](#periodpurefamilies) is flat under the stated comparison hypotheses. Equations from the compact Hodge step define an [algebraic kernel](#periodpuredualkernel) on the open family. For distinct punctures moving on a fixed projective curve, this leads to [admissibility in degree one](#periodpureopenvariation).

<a name="periodpuremoving"></a>

<details>
<summary>Local motion of distinct points · <code>PeriodPureMoving</code></summary>

[Lean source](../PeriodPureMoving.lean) · [Supporting files](../PeriodPureMoving/)

`SharpPeriods.PureMoving.verified` treats a finite family of continuous, distinct points on a compact Hausdorff surface with a complex atlas. Every path in a sufficiently small neighborhood of its initial parameter admits a continuous family of maps of the surface, initially the identity. The preimage of each initial mark is exactly the corresponding moving point.

`Disk` subtracts the chart displacement multiplied by a continuous cutoff. Near the chosen point it is translation. Near each other mark it is the identity. Compactness gives simultaneous control of preimages over the whole surface. `Labels` composes these corrections one mark at a time. The [main module](../PeriodPureMoving.lean) gives the homotopy for each sufficiently short path.

The maps need only be continuous. The result supplies simultaneous maps of the marked pair and its open complement, without asserting that these maps are homeomorphisms.

</details>

<a name="periodpureisotopy"></a>

<details>
<summary>Local simultaneous motion by homeomorphisms · <code>PeriodPureIsotopy</code></summary>

[Lean source](../PeriodPureIsotopy.lean) · [Supporting files](../PeriodPureIsotopy/)

`SharpPeriods.PureIsotopy.verified` strengthens the local motion result. A finite family of continuous points on a compact Hausdorff surface with a complex atlas, distinct at a chosen parameter, admits nearby ambient homeomorphisms carrying all initial labels to their new locations. Both directions are jointly continuous. At the initial parameter the homeomorphism is the identity.

`Plane` uses a radial Lipschitz cutoff in a disk. For a sufficiently small displacement the inverse equation is a contraction. `Surface` extends the displacement by the identity outside a compact coordinate disk. `Composition` moves the labels one at a time. The [main module](../PeriodPureIsotopy.lean) proves joint continuity of the inverses using compactness. The construction gives local trivializations for open complements and for relative points that stay distinct from the removed labels.

</details>

<a name="periodpurelinkmotion"></a>

<details>
<summary>Transport of the relative cup pairing · <code>PeriodPureLinkMotion</code></summary>

[Lean source](../PeriodPureLinkMotion.lean) · [Supporting files](../PeriodPureLinkMotion/)

`SharpPeriods.PureLinkMotion.verified` gives a topological criterion for transporting the pairing with the open complement through a cylinder.

* `Primitives` normalizes local singular primitives at points of the marking. If the marking and the ambient space have local path bases there, the normalized functions vanish on the marking and agree as germs on overlaps. Regularity and compactness of the marking allow a single function to realize these germs. Subtracting its coboundary gives a supported representative.
* `Potentials.pull` verifies the local primitive condition when first cohomology comes by pullback from a space with local primitives. A complex curve has this property.
* `transport` compares two inclusions into the cylinder, each with a commuting inclusion of the open complements. If every relative and open class at the first end lifts to the cylinder, and all three Betti transport maps respect those lifts, the cup product commutes with transport.

The cylinder, its support property, and the three transport maps are explicit inputs to the last theorem.

</details>

<a name="periodpuretravel"></a>

<details>
<summary>The cup product under path transport · <code>PeriodPureTravel</code></summary>

[Lean source](../PeriodPureTravel.lean) · [Supporting files](../PeriodPureTravel/)

`SharpPeriods.PureTravel.verified` proves invariance under the actual singular Betti transport on two stable families. The first family maps to a fixed compact surface with finite distinct moving marks. The second has empty relative part and maps to the surface avoiding those marks. The two resulting pullbacks are required to be surjective. Any function computed by the link cup followed by a fixed evaluation is then invariant.

`Correction` uses a short homotopy on the fixed surface to give maps on both path cylinders. Restriction to the ends computes the two actual Betti transports. Naturality of the cup and homotopy invariance in degree two give invariance over each short path. `Local` compares restrictions of singular transport along subpaths and proves that the value is locally constant along the whole path. The [main module](../PeriodPureTravel.lean) supplies short homotopies using the finite moving labels.

The required observations on the two total spaces are continuous. Local coordinates on the base and local trivializations of its entire families are unnecessary in this comparison.

</details>

<a name="periodpurefamilies"></a>

<details>
<summary>Cohomology of a moving open curve and its marked compactification · <code>PeriodPureFamilies</code></summary>

[Lean source](../PeriodPureFamilies.lean) · [Supporting files](../PeriodPureFamilies/)

`SharpPeriods.PureFamilies.verified` identifies the degree-one singular cohomology of an algebraic family of open curves with the complex dual of its marked compact companion. The pairing is integral-valued on the two cohomology lattices and flat for every path. The open Hodge step at p annihilates exactly the compact step at 2 − p. The open weight step at p annihilates exactly the compact step at 1 − p.

The input consists of two stable geometric pairs over the same smooth base. The marked pair has a continuous map to one fixed integral smooth projective curve and a finite collection of distinct moving labels. Its comparison on degree-one integral homology is an isomorphism. The other pair has no relative points. Its algebraic map to the curve induces an open immersion on every fiber whose image on complex points is exactly the complement of the labels.

`Complement.family` is defined by the logarithmic mixed structure on the actual open fiber. `Transfer` checks its relationship to the ambient open complement. `Evaluation` uses the link cup evaluated on one oriented integral cycle of the fixed surface, giving a single choice for the whole base. The [main module](../PeriodPureFamilies.lean) proves the annihilator identities and records effectiveness and polarizability of the weight grades. Integrality of this pairing does not claim that the chosen cycle is primitive.

</details>

<a name="periodpuredualrows"></a>

<details>
<summary>The compact periods as equations on the open family · <code>PeriodPureDualRows</code></summary>

[Lean source](../PeriodPureDualRows.lean) · [Supporting files](../PeriodPureDualRows/)

`SharpPeriods.PureDualRows.verified` treats a flat duality with a marked period model whose Hodge generators follow local primitive corrections along algebraic moving labels. The labels take values in a smooth universally closed variety. Every regular realization of the companion then has trivial deck transformation along the tested discs. The equations given by pairing with the compact Hodge columns have regular algebraic coordinates on every chart.

`Interior` evaluates both sides in local Betti frames and solves an analytic linear system. `Primitive` uses the proper extension of the labels on each disc. The equations continue holomorphically in horizontal coordinates with changes contained in the span of the endpoint covectors. `Deck` proves that the compact generators are fixed around the disc. Opposedness on the compact side and flat duality then fix all the open classes. The [main module](../PeriodPureDualRows.lean) returns to algebraic coordinates and applies the scalar arc criterion.

</details>

<a name="periodpuredualkernel"></a>

<details>
<summary>Algebraicity of the dual Hodge filtration · <code>PeriodPureDualKernel</code></summary>

[Lean source](../PeriodPureDualKernel.lean) · [Supporting files](../PeriodPureDualKernel/)

The first Hodge step on the open companion is the common kernel of equations obtained by pairing against the marked Hodge basis. `SharpPeriods.PureDualKernel.verified` proves that this kernel is an algebraic subbundle in every regular realization of the open family.

`Matrix` lifts a vector in the fiber kernel to a section in the kernel over the coordinate ring. The construction corrects a constant lift using Cramer's rule and multiplies by a minor that equals one at the point. `Subbundle` passes from the local generators and rank formula to an algebraic subbundle. The [main module](../PeriodPureDualKernel.lean) derives full row rank from independence of the compact periods and uses their dual continuation to prove regularity.

</details>

<a name="periodpuredualflags"></a>

<details>
<summary>The ordinary mixed variation on the open companion · <code>PeriodPureDualFlags</code></summary>

[Lean source](../PeriodPureDualFlags.lean) · [Supporting files](../PeriodPureDualFlags/)

`SharpPeriods.PureDualFlags.verified` derives the ordinary variation criterion from a dual marked period model. It gives parallel weights, algebraicity and transversality of the Hodge filtration, and algebraicity of every joint filtration step. The weight interval runs from one to two. Opposedness in weight two implies that the first Hodge step projects onto the entire weight-two quotient.

The [main module](../PeriodPureDualFlags.lean) proves that trivial loops on the compact grades give trivial loops on the open grades. The lower Hodge steps are transported by duality on the compact weight-one quotient. Fiberwise graded polarizability then gives a choice of parallel integral graded polarizations.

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

`Limit` shows that limiting vectors satisfy the continued equations. A limiting weight-one vector annihilates every endpoint correction. If it also lies in the limiting first Hodge step, it therefore satisfies the equations at every sufficiently small nonzero disc parameter. This gives the reverse inequality to upper semicontinuity for the only possible jump in intersection rank.

The [main module](../PeriodPureDualBoundary.lean) deals with the remaining extreme filtration steps and applies the rank criterion for boundary freeness. The zero residue gives the relative monodromy filtration. The hypotheses include a flat perfect pairing and the primitive correction of the marked generators. These hypotheses are checked for moving punctures on a fixed projective curve in [`PeriodPureOpenVariation`](#periodpureopenvariation).

</details>

<a name="periodpureopenvariation"></a>

<details>
<summary>Admissibility for moving punctures on a fixed curve · <code>PeriodPureOpenVariation</code></summary>

[Lean source](../PeriodPureOpenVariation.lean) · [Supporting files](../PeriodPureOpenVariation/)

`SharpPeriods.PureOpenVariation.verified` proves admissibility in degree one for any genus and any finite number of distinct algebraic moving punctures on a fixed integral smooth projective curve. The labels may come together at points outside the base. The relative marking of the open fiber is empty.

The hypotheses are the two stable geometric pairs, the compact integral comparison and the fiberwise open immersion and complement conditions in [`PeriodPureFamilies`](#periodpurefamilies). The labels are morphisms from the smooth base to the projective curve. No extension, analytic estimate, algebraic filtration, polarization or boundary-test witness is input.

`Model` derives the primitive correction for the actual periods of the compact Hodge basis. The cup pairing gives a dual model on the true open Betti fibers. It supplies the Hodge and weight subbundles, constant polarizable grades in weights one and two, and both boundary tests on every disc in every accepted regular realization. Admissibility holds for every interval spanning the weights. The [main module](../PeriodPureOpenVariation.lean) identifies the open structure with the one computed from any smooth projective compactification of the fiber.

</details>

## Graph complements and relative marks

Begin with [disjoint moving graphs](#periodpuregraphcurves) in a product with a projective curve. [Stratification](#periodpureunorderedstrata) allows the number of punctures to change. When both punctures and marks move, the [compact comparison](#periodpurepairs) controls weights through one. Check the bounds on the two point counts before applying it to all of relative degree one.

<a name="periodpuregraphbundle"></a>

<details>
<summary>Stability for graph complements · <code>PeriodPureGraphBundle</code></summary>

[Lean source](../PeriodPureGraphBundle.lean) · [Supporting files](../PeriodPureGraphBundle/)

`SharpPeriods.PureGraphBundle.verified` proves local topological triviality and Betti stability over any parameter space. The ambient space is homeomorphic over the base to the complement of selected graphs of continuous distinct labels on a fixed compact Hausdorff surface with a complex atlas. Another selection of those labels determines the relative marking.

`Fiber` carries each reference point by the surface homeomorphism and then by the inverse of the given presentation. The maps in both directions are jointly continuous. The [main module](../PeriodPureGraphBundle.lean) identifies the relative marking under these maps, establishing local triviality of the actual pair.

</details>

<a name="periodpuregraphcurves"></a>

<details>
<summary>The actual family obtained by removing moving graphs · <code>PeriodPureGraphCurves</code></summary>

[Lean source](../PeriodPureGraphCurves.lean) · [Supporting files](../PeriodPureGraphCurves/)

`SharpPeriods.PureGraphCurves.verified` takes a smooth quasi-compact complex base, one integral smooth projective curve of arbitrary genus and finitely many algebraic maps from the base to the curve. Their values are distinct at each complex point of the base. The theorem constructs the complement of their closed graphs in the product and proves admissibility of its intrinsic singular cohomology in every degree. It also applies to any open immersion with this same image on complex points.

`Scheme` identifies the complex points of the open scheme and proves that the restriction to each scheme fiber is an open immersion with the prescribed punctures. `Family` supplies local topological trivializations, constructs the two stable geometric pairs and checks every geometric hypothesis in [`PeriodPureOpenVariation`](#periodpureopenvariation). `Degrees` shows that outside degree one the fibers have rank at most one and pure cohomology in the prescribed degree.

The [main module](../PeriodPureGraphCurves.lean) returns the two disc tests, the ordinary comparison and parallel graded polarizations on the true Betti spaces. The weights in degree one are contained in the interval from one to two. It checks agreement with every smooth projective compactification of the fibers. There is no disjointness requirement on extensions of the sections to boundary points outside the base. The relative part of the open family is empty.

</details>

<a name="periodpuregraphdescent"></a>

<details>
<summary>Descent for open curves · <code>PeriodPureGraphDescent</code></summary>

[Lean source](../PeriodPureGraphDescent.lean) · [Supporting files](../PeriodPureGraphDescent/)

`SharpPeriods.PureGraphDescent.verified` works with stable Betti pairs over smooth bases. `Models` chooses a smooth projective compactification of each open curve and records finiteness of its relative marks. The resulting Hodge and weight flags are independent of these choices. `compatible` compares them under the actual canonical isomorphism on Betti cohomology after base change.

`Good P i l` asserts existence of these models and admissibility in the indicated weight interval. A proper étale surjection with stable pullback descends this conclusion by trace. The proof constructs the downstairs compactifications by composing with inverse scheme isomorphisms of fibers. In the absolute case `Absolute.all` gives ordinary graded polarizations and the two boundary tests for every weight interval containing the variation. `ordered` and `product` treat an ordered graph complement presented with any boundary having no complex points.

</details>

<a name="periodpureunordered"></a>

<details>
<summary>Curves with unordered moving punctures · <code>PeriodPureUnordered</code></summary>

[Lean source](../PeriodPureUnordered.lean) · [Supporting files](../PeriodPureUnordered/)

`SharpPeriods.PureUnordered.verified` treats a smooth quasi-compact base and a family that becomes a product with a smooth integral projective curve after a proper étale surjection. A closed subscheme finite étale over the base specifies the punctures. Their number must be constant. The `connected` field proves this automatically for a preconnected base.

* `complement` takes a quasi-compact ambient scheme locally of finite type over ℂ and constructs the open subscheme by removing the closed image. `any` accepts an open immersion from a quasi-compact scheme locally of finite type with the same image on complex points.
* `Ready.all` gives local topological products and canonical mixed structures in every cohomological degree. The result includes ordinary graded polarizations and admissibility in every interval containing the weights. In degree one these weights lie in [1, 2].
* `Complement` identifies the pulled-back open with a graph complement. `Products` orders the punctures by a finite étale cover, uses duality on the ordered product, and descends both the topological products and the variation.

There is no ordering hypothesis on the original family. The relative boundary has no complex points. Monodromy may permute punctures, and the theorem does not assert trivial deck action downstairs. The proper étale product presentation is a hypothesis on the projective family.

</details>

<a name="periodpureunorderedstrata"></a>

<details>
<summary>Stratifying arbitrary families of punctures · <code>PeriodPureUnorderedStrata</code></summary>

[Lean source](../PeriodPureUnorderedStrata.lean) · [Supporting files](../PeriodPureUnorderedStrata/)

`SharpPeriods.PureUnorderedStrata.verified.product` starts with any closed subscheme of the product of an affine complex base of finite type and a smooth proper integral complex curve. It constructs the open complement and proves that a single finite partition of the base into smooth algebraic strata works in all cohomological degrees. The removed locus can have multiplicities, collisions, ramification and whole fibers. The `any` field extends this to separated smooth curve families trivialized by a proper étale surjection, given an open immersion with the complementary image on complex points.

* In `Removal`, the dense open construction on each integral base subvariety either finds a finite étale presentation of the punctures or recognizes the whole fiber as removed. Noetherian induction gives the partition. The finite étale presentation has constant degree there.
* `Intrinsic` identifies the original fiber structures of `DeligneCurveBase` on the restricted family with the filtrations computed from any smooth compactification. If the open is empty the Betti groups vanish.
* `Systems` gives local topological products and `PureGraphCurves.Result` on the original transported fiber structures. This includes graded polarizations, ordinary comparison and admissibility in every interval containing the weights. The boundary tests apply to the variation on each stratum.

The open family has empty relative marking. The results allow branching and variation of the number of punctures across strata. They keep the proper ambient family isotrivial.

</details>

<a name="periodpureinclusions"></a>

<details>
<summary>Relative labels over a smooth base · <code>PeriodPureInclusions</code></summary>

[Lean source](../PeriodPureInclusions.lean) · [Supporting files](../PeriodPureInclusions/)

`SharpPeriods.PureInclusions.verified.relative` treats a stable relative pair whose absolute family satisfies `PureUnordered.Ready`. The marking must be finite on all fibers. In degree one it can have at most one point. The resulting admissibility holds over the original smooth base, without passing to strata. The `flat` comparison comes from the actual inclusion of the empty boundary, and the Hodge and weight flags are those of any smooth compactification.

`graphs` starts with two lists of maps to a smooth integral projective curve from a smooth quasi-compact base. They must be jointly distinct on each complex fiber. It removes the first union of graphs and uses the actual scheme pullback of the second union as relative boundary. For any sizes of the lists it proves local topological products. It proves canonical admissibility in every degree other than one for any number of relative points. In degree one it proves admissibility for at most one relative point and any number of punctures. No compactification is needed as additional input.

`products` establishes the joint topological triviality for any presentation with the same incidences on complex points. It uses the isotopies for the combined list to identify the relative sets as well as the graph complements.

</details>

<a name="periodpurepointed"></a>

<details>
<summary>Relative points in a family of punctured curves · <code>PeriodPurePointed</code></summary>

[Lean source](../PeriodPurePointed.lean) · [Supporting files](../PeriodPurePointed/)

`SharpPeriods.PurePointed.verified.curve` gives one smooth stratification for both the open and relative family. The hypotheses on the ambient curve and the moving punctures are those of [`PeriodPureUnorderedStrata`](#periodpureunorderedstrata). The relative marking is a closed immersion into the open family. In each fiber its complex points must be empty, a singleton, or the whole open fiber. `one` verifies this condition if the composite to the base is injective on complex points, as for a section.

The conclusion is about the intrinsic singular cohomology filtrations on each stratum, simultaneously for all degrees. Absolute cohomology detects relative cohomology in positive degrees because there are no endpoint differences. Degree zero is treated separately. Relative supports are included in the choice of strata. Several distinct relative endpoints on the same connected fiber may contribute weight zero in degree one and are outside this argument.

`verified.sub` gives the transfer used here in general. An injective map of stable Betti systems preserving both mixed filtrations and rational classes pulls admissibility back to the source, with no bound on weight by cohomological degree. The proof constructs the ordinary variation through strict inverse images, restricts and integrally normalizes the forms on each graded piece, and transfers both boundary tests.

</details>

<a name="periodpurepairs"></a>

<details>
<summary>The compact contribution to relative cohomology of moving open curves · <code>PeriodPurePairs</code></summary>

[Lean source](../PeriodPurePairs.lean) · [Supporting files](../PeriodPurePairs/)

`SharpPeriods.PurePairs.verified` uses disjoint lists of ordered moving punctures and relative points in a fixed smooth integral projective curve over a smooth quasi-compact base. It applies to the open graph complement, including the explicit scheme in [`PeriodPureInclusions`](#periodpureinclusions).

The actual inclusion of the open pair into the compact pair defines a flat pullback on degree-one singular cohomology. The `Comparison` module computes its action after identifying the compact fiber with the fixed projective curve. The map preserves the mixed structures and its range is exactly weight at most one. The Hodge and weight filtrations on the range are the strict images of the compact filtrations. The proof gives preservation of this range under arbitrary path transport.

For at most one puncture the map is onto. Thus the full relative cohomology in degree one is a variation and is admissible in the interval [0, 1]. Any number of relative points is allowed, without further stratification. For at most one relative point and any number of punctures the other comparison in `PeriodPureInclusions` gives admissibility in [1, 2]. When both lists have more than one point, the compact comparison controls the weights through one. This argument leaves the extension by weight two untreated.

</details>

<a name="periodpurelocalcurves"></a>

<details>
<summary>Locally isotrivial punctured families · <code>PeriodPureLocalCurves</code></summary>

[Lean source](../PeriodPureLocalCurves.lean) · [Supporting files](../PeriodPureLocalCurves/)

`SharpPeriods.PureLocalCurves.verified` removes the need for a single proper étale trivializing cover of the base in the stratified theorems. It applies over affine complex bases of finite type. For each scheme point of the base, a quasi-compact smooth base change whose image contains the point must make the ambient family a product with a smooth integral projective curve. The ambient family is separated and smooth of relative dimension one.

* `lift` proves a multisection theorem for a morphism locally of finite type to an integral affine base that reaches its generic point. Over a dense principal open, the morphism admits a section after finite étale surjective base change. The proof takes a closed point of the generic fiber using a maximal ideal and the finiteness theorem for fields of finite type. It spreads the image of the affine coordinate ring into a finite étale cover.
* `Trivialization` applies this construction on every integral base subvariety. A further common principal restriction gives finite étale presentations of the punctures and handles fibers removed in their entirety.
* `curves` concerns the actual scheme complement of an arbitrary closed subscheme. `marked` allows an open immersion with the same complex image and a relative marking empty, singleton or whole on each open fiber.
* `simultaneous` gives a common smooth partition for any finite collection of such families, subject to an additional selectable base condition. `Works` specifies the canonical admissible systems in every degree and local products for the absolute pairs.

The construction works across changes of puncture multiplicity and cardinality by stratifying the base. The Hodge structures on the strata are those of the original singular cohomology fibers, transported via their canonical identifications. Non-isotrivial ambient curves and several distinct relative marks on a connected open fiber are outside the scope of this theorem.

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

Projection onto each real coordinate and the common simplex parameter
gives an empty-interior semialgebraic graph. A nonzero product of defining
polynomials vanishes there. In prime quotients of the algebra of all
complex functions on the simplex the parameter either specializes to a
constant, in which case every function specializes to a constant, or
each coordinate is algebraic over the parameter. Prime avoidance then
gives the asserted bound in the original coordinate algebra.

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

The proof subdivides into affine charts, replaces edges by tame chains
modulo boundaries and places their supports on closed algebraic curves.
It does this for a basis of relative homology, then takes a finite union.
Detection removes one hypothesis from the two-sided comparison theorem.
The Hodge condition on joint images for arbitrary pairs is a separate
existence problem.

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

For detection alone, the existence and uniqueness of compatible filtrations
is equivalent to each finite joint image being a mixed substructure. Dually,
for generation alone use the joint kernels. These tests concern solely
known mixed structures and ordinary cohomology. They still need proof for
any new class of pairs to which one applies the one-sided theorem.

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

Write $h=\dim H^1(X,Y)$ and
$D=2h-\dim W_0-\dim W_1-2\dim F^1$.
`criterion` proves $D\ge 0$. Equality is necessary and sufficient
for a unique mixed Hodge structure compatible with the intrinsic
curve theory. Its filtrations must be exactly the steps just computed.
`maximal` constructs a strict, effective, graded-polarizable theory
on these objects and `largest` proves that every functorial extension
of the curve theory agrees with it on its domain.

The construction of the filtrations, their uniqueness and the numerical
criterion are unconditional. The assertion that $D=0$ for all
higher-dimensional pairs is open here.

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

`products` proves the equality for the scheme product with the product
marking when both factors have path-connected complex points and satisfy
the equality for their relative and absolute H¹. Neither marking needs
to be connected. The proof uses the product splitting on absolute H¹ and
puts the remaining relative classes in weight zero. The result iterates.
In particular, all finite products of path-connected curve schemes
with arbitrary product markings have the unique compatible mixed H¹.
The full homological splitting and family theorem in
[CurveProducts](#periodcurveproducts) have extra hypotheses on the
markings.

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

As a result, the numerical equality for [CurvePullbacks](#periodcurvepullbacks)
passes to products of such marked schemes. The theorem iterates and
includes unmarked path-connected curves in products of arbitrary dimension.
For admissibility on a stable base, it suffices that two regular comparisons
induce such a product at one fiber per path component and that the factors
already have admissible intrinsic variations.

</details>

<a name="periodcurvevariation"></a>

<details>
<summary>Relative degree one over a smooth base · <code>PeriodCurveVariation</code></summary>

[Lean source](../PeriodCurveVariation.lean) · [Supporting files](../PeriodCurveVariation/)

The input is a stable geometric pair with separated projection. Its
fibers have the canonical flags of [CurvePullbacks](#periodcurvepullbacks).
The interval of possible weights is 0 through 2. The numerical equality
needed for a mixed structure holds on every curve pair.

For any finite family of regular maps to pairs where this equality
holds, joint generation of H¹ by pullback at one point of each path
component implies the equality for the unknown pair on the whole base.
Admissibility of the known variations then implies admissibility of the
new one. The conclusion includes the intrinsic flags, parallel graded
polarizations, algebraic bundles, transversality and both disc tests
for every differential realization. The reverse-direction theorem uses
jointly injective pullbacks and the rank equality on the unknown fibers.
It also needs only one Betti rank test per path component.

</details>

## Testing differential equations on curves

Here the object under test is an algebraic connection. The [curve criterion](#periodcurvetest) relates stable lattices and quasi-unipotent monodromy to definability of branches under the stated chart hypotheses. For inhomogeneous systems on a punctured line, see the [descent of matching solutions](#periodcurvecomparison) under global nilpotence.

<a name="periodcurvetest"></a>

<details>
<summary>Testing an algebraic connection on curves · <code>PeriodCurveTest</code></summary>

[Lean source](../PeriodCurveTest.lean) · [Supporting files](../PeriodCurveTest/)

The closed statement is `SharpPeriods.CurveTest.verified` in
[Theorem.lean](../PeriodCurveTest/Theorem.lean). It proves a criterion for the
definability of horizontal branches in the period language of Paper 5.
The input is a matrix one-form $`\sum_i Y_i\,du_i`$ over a finitely
generated complex algebra $K$.

**What the curve tests say**

* [Trait.lean](../PeriodCurveTest/Trait.lean) quantifies over maps from $K$ to a curve
  **function field** $L$. At a discrete valuation with parameter $t$,
  the operator on rows is $`t\,d/dt`$ plus right multiplication by
  $`\sum_i (t\,du_i/dt)Y_i`$. The map need not land in the valuation
  ring $R$. In particular the tests include infinity and limits
  outside the affine chart.
* [Arc.lean](../PeriodCurveTest/Arc.lean) separates two conditions. `Stable` asks for a
  finitely generated full $R$-lattice invariant under this operator.
  `Monodromy` asks for quasi-unipotence of the right deck matrix of
  an actual invertible fundamental solution on the logarithmic cover
  of each punctured disc. These disc maps take values in the complex
  points of $K$. Each coordinate function is holomorphic on the
  punctured disc and meromorphic and algebraic as a germ at zero.
* [Equivalence.lean](../PeriodCurveTest/Equivalence.lean) proves that the two conditions
  together are equivalent to `Test`, the existence on each curve of
  a stable full lattice with a rational split annihilator on its
  reduction modulo $t$. One quasi-unipotent solution on some smaller
  disc suffices. Fundamental solutions exist on every test disc.
  [Monodromy.lean](../PeriodCurveTest/Monodromy.lean) gives an annihilator of degree
  exactly the rank on **every** stable full lattice.

[Normalization.lean](../PeriodCurveTest/Normalization.lean) realizes these valuation
rings as localizations of finite type normal curves at closed points.
[Uniformizer.lean](../PeriodCurveTest/Uniformizer.lean) constructs the operator at any
uniformizer. [Local.lean](../PeriodCurveTest/Local.lean) solves the generator equations
analytically, recovering all algebraic relations by Nakayama's lemma.
[Path.lean](../PeriodCurveTest/Path.lean) constructs genuine punctured-disc maps from the
field maps. [ArcPlace.lean](../PeriodCurveTest/ArcPlace.lean) proves the converse by
restricting the valuation on convergent Laurent germs to a finite
extension of the rational function field. The arguments apply also
to constant curves, resonant residues and rank zero.

**How the test enters the period theorem**

[Graph.lean](../PeriodCurveTest/Graph.lean) treats a connected étale sheet, a compatible
map of the input algebra to its function field and a rational flat
system on the sheet. The theorem `equation` gives
`Descent.GraphsOn A P.localMatrix 1`. Every scalar or tuple branch
in this predicate has a graph definable in `Leaves` on the entire
semialgebraic cut. Only the evaluated branch has to be single-valued.
There is no exclusion along the artificial denominators used in
restriction of scalars.

* [Projective.lean](../PeriodCurveTest/Projective.lean) obtains the projective atlas
  internally. [Axis.lean](../PeriodCurveTest/Axis.lean) interprets each transverse
  generic valuation over the constants of its Euler derivative.
* [Lifts.lean](../PeriodCurveTest/Lifts.lean) realizes all conjugates over that valuation
  simultaneously in a complex curve field. A change of scalar
  embedding fixes the finite set of coefficients needed by
  [Presentation.lean](../PeriodCurveTest/Presentation.lean). No holomorphic assertion is
  transported across a field automorphism.
* [Restriction.lean](../PeriodCurveTest/Restriction.lean) recovers the ground-field rows
  by independence of embeddings. [Change.lean](../PeriodCurveTest/Change.lean) treats
  ramification of degree $e$ and the shifts $(q+j)/e$ of the
  annihilator on successive layers. The parameter may differ from a
  pure power by a nonconstant unit.

The graph result is qualitative. This subtree does not price the curve
tests or derive regular singularity or an integral Hodge variation from
the existence of an arbitrary mixed Hodge module. The connection and
its compatibility with the given chart are inputs here.

</details>

<a name="periodcurvecomparison"></a>

<details>
<summary>Inhomogeneous equations on a punctured line · <code>PeriodCurveComparison</code></summary>

[Lean source](../PeriodCurveComparison.lean) · [Supporting files](../PeriodCurveComparison/)

On the two charts of a cut punctured complex line, solve a linear inhomogeneous system and read the differences on each component of the overlap. [Surjection](../PeriodCurveComparison/Surjection.lean) realizes arbitrary prescribed differences by rational right-hand sides. For a globally nilpotent system, matching solutions descend to a rational solution regular on the line.

[Theorem](../PeriodCurveComparison/Theorem.lean) collects the existence, rationality and descent statements under `CurveComparison.verified`.

</details>
