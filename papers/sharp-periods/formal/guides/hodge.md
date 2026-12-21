# Mixed Hodge structures and their limits

[Guides by topic](../README.md#guides-by-topic) · [Module index](modules.md) · [Proof of Theorem 1.1](../../../../docs/SharpPeriods.md)

[Theorem 1.1](#periodmixedlanguage) does not require a mixed Hodge structure on every algebraic pair. To work with mixed structures on a smooth stratum, distinguish two questions. Can specified Betti filtrations be realized by algebraic subbundles? If the filtrations are unknown, do [comparisons with known systems](#periodsaitodiagrams) determine them?

For a graded-polarizable variation, the [disc criterion](#periodschmiddisc) relates admissibility to the existence of a unique limiting mixed Hodge structure on nearby cohomology. The limit uses the specialized Hodge filtration and the relative monodromy weights. Each original weight step must be a substructure.

## Topics

Choose a topic, then expand a note for the hypotheses, results and Lean files.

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

[Lean source](../PeriodVariation.lean) · [Supporting files](../PeriodVariation/)

Import `PeriodVariation`. The main namespace is
`SharpPeriods.Variation`.

* `horizontal` proves the holomorphic linear system for the
  actual integrals of a finite system of intrinsic classes and
  any parallel Betti class. The entries of the system come
  from `FormalConnection.gauss` on relative cohomology.
  The classes need not be independent.
* `finite_horizontal` differentiates an individual period
  by applying the connection to its cohomology class.
  The class must be in a finitely generated stable submodule.
  `differentiates` applies to every class when the module
  is finite.
* `initial` identifies the integral at arbitrary transported
  classes with the solution arising from one initial class
  under a continuous product trivialization.
* `transport_matrix` constructs a single fundamental
  matrix for a cohomology basis. It transports the vectors
  of actual period values for all initial Betti classes
  and all paths in the trivialization. `verified` combines
  this result and covariant differentiation.

**How the comparison works**

The ordered coordinates on the base have a dual family of
derivations and their differentials span the module of
Kähler differentials. The analytic chart is open and stable
under contraction in each coordinate. Its image on the
base is semialgebraic.

Take simultaneous absolute lifts of the intrinsic classes.
Adjoin scalar weight variables to the entire diagram. On
the preimage of a coordinate slice evaluate those variables
by a holomorphic solution of the adjoint equation. The
absolute coboundary vanishes on every smooth test germ
there. Stokes gives one ordinary pairing on the whole
preimage, whose restriction at either endpoint is the
weighted sum of the relative periods. Transported Betti
classes have the same image in this preimage.

Conservation against every adjoint solution along each
coordinate gives a differential equation and analyticity
by successive one-variable fundamental matrices. This
argument uses no smoothness of the cycles, the paths or
the initial function of period values. For a basis,
algebraic flatness also yields zero curvature of the matrix
and a single holomorphic fundamental matrix on the chart.

These results do not assert that every relative
cohomology module is finite, or that integration is an
isomorphism onto the dual of Betti homology.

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

On a compact analytification the cocycle is unique. Two degree-one Hodge classes for different markings with the same absolute class have **the same values on every continuous edge**. This uses the maximum principle for the real and imaginary parts of the global primitive of their difference. The result is valid in every ambient dimension and does not assume a Hodge decomposition.

</details>

## Algebraicity of the two filtrations

A [rational weight step](#periodhodgeweights) must be parallel. For a holomorphically varying Hodge step, test algebraicity by [definability of ratios of minors](#periodhodgeflags) or by [holomorphic extension in projective coordinates on arcs](#periodhodgearcs). Then check Griffiths transversality.

<a name="periodhodgeweights"></a>

<details>
<summary>Algebraizing rational weight flags · <code>PeriodHodgeWeights</code></summary>

[Lean source](../PeriodHodgeWeights.lean) · [Supporting files](../PeriodHodgeWeights/)

[Theorem.lean](../PeriodHodgeWeights/Theorem.lean) proves the closed result
`SharpPeriods.HodgeWeights.verified`. Work on a smooth Betti stratum
of an arbitrary algebraic pair. Take any regular realization of
its rational perverse layer, including the constructed one.

A field of subspaces of relative cohomology spanned by rational
classes is parallel **if and only if** it is the fiber of an
algebraic subbundle preserved by the full left action of
differential operators. The subbundle is unique as a subsheaf.
On every open, membership of a section is tested on all complex
fibers. This correspondence preserves inclusions and applies to
morphisms and to whole increasing weight filtrations.

1. [Quotients](../PeriodHodgeWeights/Quotients.lean) and [Determinant](../PeriodHodgeWeights/Determinant.lean)
   use the integral Betti lattice on the quotient. In two integral
   bases the change of coordinates has determinant $\pm1$.
2. [Minors](../PeriodHodgeWeights/Minors.lean) removes the sign by taking products of two
   maximal minors of the matrix of periods against the dual frame.
   The products are [holomorphic](../PeriodHodgeWeights/Holomorphic.lean) and
   [definable](../PeriodHodgeWeights/Simplex.lean) even when the frame has monodromy.
   [Regular](../PeriodHodgeWeights/Regular.lean) proves they are regular on the affine chart.
3. On a [principal open](../PeriodHodgeWeights/Ratio.lean), Cramer's rule expresses the
   kernel by [regular generators](../PeriodHodgeWeights/Vectors.lean) with a retraction.
   The [cover](../PeriodHodgeWeights/Tiles.lean) includes all scheme points.
   [Operators](../PeriodHodgeWeights/Operators.lean) differentiates the vanishing
   periods and proves invariance under all differential operators.

The rational subspaces are inputs. This construction requires no
algebraic weight data. It does not choose the canonical weights
of an arbitrary singular fiber.

</details>

<a name="periodhodgeflags"></a>

<details>
<summary>Hodge flags on a geometric period stratum · <code>PeriodHodgeFlags</code></summary>

[Lean source](../PeriodHodgeFlags.lean) · [Supporting files](../PeriodHodgeFlags/)

[Theorem.lean](../PeriodHodgeFlags/Theorem.lean) proves `SharpPeriods.HodgeFlags.verified`.
The subspaces in this theorem may vary under parallel transport.

* A field of complex Betti subspaces corresponds to an algebraic
  subbundle if and only if it satisfies [Step](../PeriodHodgeFlags/Criterion.lean).
  In a local algebraic frame for the de Rham bundle, take the
  maximal minors of any basis of the subspace. These projective
  coordinates must have local holomorphic lifts and their ratios
  must have definable graphs on the algebraic chart. Both conditions
  are [independent of the basis](../PeriodHodgeFlags/Frame.lean).
* [Algebraization of the minors](#periodhodgecoordinates),
  followed by [normalization](../PeriodHodgeFlags/Normalization.lean), gives generators
  and a retraction on [principal opens](../PeriodHodgeFlags/Bundle.lean). They recover
  the subspace everywhere. Conversely, [algebraic frames](../PeriodHodgeFlags/Frames.lean)
  give the required coordinates.
* For nested steps, [analytic Griffiths transversality](../PeriodHodgeFlags/Probe.lean)
  tests derivatives of arbitrary local holomorphic sections in
  a horizontal frame. It is [equivalent](../PeriodHodgeFlags/Transverse.lean) to lowering
  of the algebraic filtration by the connection. Hence a decreasing
  Hodge flag with these properties gives a filtration compatible
  with the [order of every differential operator](../PeriodHodgeFlags/Operators.lean).

The criteria are [independent of the regular realization](../PeriodHodgeFlags/Transfer.lean).
The theorem does not assert the existence or definability of
a canonical Hodge flag for every algebraic pair.

</details>

<a name="periodhodgecoordinates"></a>

<details>
<summary>Algebraization of projective coordinates · <code>PeriodHodgeCoordinates</code></summary>

[Lean source](../PeriodHodgeCoordinates.lean) · [Supporting files](../PeriodHodgeCoordinates/)

[Theorem.lean](../PeriodHodgeCoordinates/Theorem.lean) proves `HodgeCoordinates.verified`.
Let a smooth complex affine scheme have étale coordinates. Let
$p_i$ be finitely many coordinates, up to a common nonzero factor
at each complex point. Assume there are local holomorphic lifts
and each ratio $p_i/p_j$ has a definable graph in the auxiliary
structure for periods, with value zero when $p_j=0$.

At every point $x$ and for each $j$ with $p_j(x)\ne 0$,
[Regular](../PeriodHodgeCoordinates/Regular.lean) supplies regular functions $b_i$ on the
whole affine chart such that $b_j(x)\ne 0$ and $b_i p_k=b_k p_i$
everywhere. For projective points, this gives regular coordinates
on a Zariski neighborhood of $x$. No assumption of an algebraic
pole set, global lift or flatness enters the proof.

* A definable meromorphic function on a punctured complex line
  has only [finitely many discontinuities](../PeriodHodgeCoordinates/Poles.lean). Clearing
  the exceptional values gives a polynomial identity.
* [Interpolation](../PeriodHodgeCoordinates/Lines.lean) on countably many slices gives a
  generic identity in several variables, allowing discontinuities
  at the poles. [Étale interpolation](../PeriodHodgeCoordinates/Sheets.lean) and
  [continuation](../PeriodHodgeCoordinates/Column.lean) compare the homogeneous coordinates.
* [Orders of vanishing](../PeriodHodgeCoordinates/Detection.lean) agree with powers of the
  maximal ideal. [Taylor polynomials](../PeriodHodgeCoordinates/Expansion.lean) and
  [Krull intersection](../PeriodHodgeCoordinates/Krull.lean) prove that a local holomorphic
  division of algebraic functions gives a [regular division](../PeriodHodgeCoordinates/Division.lean)
  in the algebraic local ring. This removes the indeterminacy at
  the chosen point.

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

[Regular](../PeriodHodgeRoots/Regular.lean) proves that an algebraic implicit germ in one
variable vanishes locally or is a monomial times a regular unit.
Division by the coordinate decreases the analytic order. The
[cluster construction](../PeriodAlteration/Roots.lean) then separates
the roots recursively, using the common exponent
$e=\prod_{j=1}^m j!$. No squarefreeness hypothesis is needed.

`fractions` also works for coefficient germs that are quotients of
regular implicit germs with denominators nonzero near the puncture.
Scaling each root by the product of the denominators makes all
coefficients regular. Dividing the resulting roots by that product
after substitution gives the required meromorphic germs.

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

1. For each ratio of coordinates, take the scalar coefficients in
   the interpolation basis. Restrict them to each complex affine
   line meeting the principal open. Test [meromorphic extension](../PeriodHodgeCurves/Boundary.lean)
   at the missing points and at infinity. In the interior
   meromorphicity already follows from holomorphy of the field.
2. [On the projective line](../PeriodHodgeCurves/Line.lean), this is equivalent to
   a polynomial identity with a nonzero denominator. Separate
   rationality and local division yield [regular projective
   coordinates](../PeriodHodgeCurves/Projective.lean). A [finite cover](../PeriodHodgeCurves/Cover.lean)
   recovers the definable graphs of all the ratios.
3. [After ramification](../PeriodHodgeCurves/Sheets.lean) the test is equivalent to
   meromorphicity on the individual sheets. It only requires
   invertibility of the interpolation matrix off the center.
   [Descent under the power map](../PeriodHodgeCurves/Power.lean) removes the
   ramification from the scalar criterion.

The [test on meromorphic arcs](#periodhodgearcs)
constructs these lifts and dispenses with interpolation in the
statement for Hodge flags.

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

**Criterion.** The subspaces form an algebraic subbundle exactly
when, on every such punctured arc, their projective coordinates
extend holomorphically across zero. The test uses a local lift
nonzero at the center. It is equivalent to meromorphicity of
all the coordinate ratios and to the
[global definability test](#periodhodgeflags).
There is no hypothesis of an algebraic filtration or of a
compactification. [Closure](../PeriodHodgeArcs/Closure.lean) gives a sufficient local
condition in projective coordinates, allowing regular changes of
generators.

* To prove sufficiency, take the [preimages of coordinate
  lines](../PeriodHodgeArcs/Lines.lean) under the affine étale chart. One
  [primitive element](../PeriodHodgeArcs/Primitive.lean) separates their sheets
  away from a finite set. [Cramer's rule](../PeriodHodgeArcs/Coordinates.lean)
  expresses every regular function in its powers.
* The [monic equation](../PeriodHodgeArcs/Roots.lean) and
  [ramified roots](#periodhodgeroots) produce
  [meromorphic lifts](../PeriodHodgeArcs/Branches.lean) of every sheet. This
  verifies the [interpolation test](#periodhodgecurves)
  at all missing points and at infinity.
* In the other direction a finite regular cover gives
  [meromorphic ratios](../PeriodHodgeArcs/Ratios.lean). Removing common poles and
  zeros gives a [holomorphic projective lift](../PeriodHodgeArcs/Lift.lean).

For indexed rational mixed data, also require increasing parallel
weights, decreasing Hodge steps, Griffiths transversality and
flat graded polarizations. [Variation](../PeriodHodgeArcs/Variation.lean) proves
that these conditions together with the arc test are necessary
and sufficient for realization on **any** regular perverse period
bundle. The [equivalence of categories](#periodmixedequivalence)
then recovers the given data. This criterion does not supply
canonical Betti Hodge flags for a general algebraic pair.

</details>

<a name="periodhodgebundles"></a>

<details>
<summary>Algebraic Hodge filtrations on a smooth scheme · <code>PeriodHodgeBundles</code></summary>

[Lean source](../PeriodHodgeBundles.lean) · [Supporting files](../PeriodHodgeBundles/)

The entry point is `SharpPeriods.HodgeBundles.verified : SharpPeriods.HodgeBundles.Claims`. Start with a smooth complex scheme, a locally free sheaf of modules of finite type carrying a flat algebraic connection, and a comparison with a Betti system. The comparison identifies the fibers and the sheaf of local flat sections.

**From sheaves to local variations**

- `Sheaves` proves exactness of the stalk functor on a short exact sequence of sheaves of modules. A locally free quotient of finite type gives a retraction of the inclusion on every stalk. The resulting complex fiber maps preserve rank, and images are spanned by the classes of local algebraic sections.
- `Weights` constructs the flat connection on an invariant subsheaf. A horizontal dual restricts to a horizontal dual. A horizontal section maps to a horizontal section. Two simultaneous local trivializations then identify the Betti image as a parallel subspace.
- `Projection` builds a holomorphic retraction onto the column space of a varying rectangular matrix. It uses a fixed left inverse at the center of the neighborhood. The retraction descends to a graded piece, and its derivative takes values in the preceding Hodge step.
- `Flat` forms this matrix by evaluating algebraic sections in a flat dual frame. `Flat.variation` computes the derivative on an arbitrary holomorphic curve by an algebraic tangent field. `Flat.projector` uses Griffiths transversality for the sections. The rank and local constancy arguments work also for steps of rank zero.
- `Filtration` supplies `Part.ofQuotient`, `Bifiltered.filtration` and `FilteredLeft.algebraic`. The latter starts with the order filtration on finite-order differential operators. `Realizes.parallel` and `Realizes.charts` derive the parallel weight filtration and the tests for holomorphicity and Griffiths transversality on every weight quotient. `Polarized.system` combines these with the fiber polarizations.

**Transport and sharpness**

`Betti.travels_iff` identifies all transported Betti functionals with the intrinsic horizontal transport. `Betti.branch_iff` compares the resulting relations on a semialgebraic incidence, including restrictions crossing charts. `Polarized.rational` derives rational exponents using the integral lattice, polarization and curve regularity. `Polarized.global`, `Polarized.local_graph` and `Polarized.stratum` give the corresponding graph and sharp-language results.

The comparison, the identification of fiber filtrations, an integral lattice, the pointwise polarization conditions, parallelism of the forms and regular singularity are inputs to this criterion. The construction of the analytic projectors and frames is internal. The criterion requires no definability assumption on the comparison and no assumption of trivial monodromy on the entire bundle.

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

[The criterion](../PeriodMixedFlags/Criterion.lean) is necessary and sufficient on
**every** regular perverse realization, including the canonical one.

* The weight subspaces must be parallel.
* In local algebraic bundle frames, the Hodge subspaces must have
  [holomorphic, definable projective coordinates](#periodhodgeflags).
  In horizontal frames they must satisfy Griffiths transversality.

No algebraic filtration, constant intersection rank, joint local
splitting or affine lifting hypothesis is needed. The resulting
filtered left differential module realizes the **specified**
polarizations as well as the subspaces. The criterion does not
construct canonical Betti Hodge data for arbitrary varieties.

**Why the steps on the quotients are algebraic**

1. Nonvanishing minors show [upper semicontinuity](../PeriodMixedFlags/Semicontinuity.lean)
   of $\dim(W_i\cap F^p)$ in the Zariski topology on complex points.
   On a graded piece, opposite steps at complementary indices have
   [dimensions adding to the total dimension](../PeriodMixedFlags/Dimension.lean).
2. [Rank-nullity](../PeriodMixedFlags/Growth.lean) computes the increase of each
   intersection dimension from its dimension on the preceding
   weight. The sum for complementary indices is locally constant
   by induction. Neither summand can jump up nearby, so
   [both ranks are locally constant](../PeriodMixedFlags/Constancy.lean).
3. [Lifting vectors](../PeriodMixedFlags/Intersection.lean) gives split subbundles.
   [Clearing denominators](../PeriodMixedFlags/Affine.lean) gives the induced sum of
   sections on every affine open. [Assembly](../PeriodMixedFlags/Assembly.lean) produces
   the filtered left action and the graded Hodge structures.

For indexed rational data, [a rational morphism has a unique strict
algebraic lift](../PeriodMixedFlags/Lift.lean) exactly when it preserves the two
families of Betti subspaces. This includes strictness on
[scheme stalks and affine sections](#periodmixedstalks).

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

[Grade](../PeriodRationalHodge/Grade.lean) proves fullness of the actual integral subquotient
of a full lattice by rational subspaces. [Fractions](../PeriodRationalHodge/Fractions.lean)
identifies its rational points. [Naturality](../PeriodRationalHodge/Naturality.lean) shows that the
unique lattice conjugation restricts and descends. [Fiber](../PeriodRationalHodge/Fiber.lean) and
[Form](../PeriodRationalHodge/Form.lean) prove that the inverse dual of transport in relative singular
homology preserves the graded lattices, conjugations and bilinear forms.
[Uniform](../PeriodRationalHodge/Uniform.lean) gives one positive multiplier making the forms
integral in all degrees of the weight filtration on the entire finite-type
base. These results use the supplied Hodge filtration and graded
polarizations. They are independent of the proof of [Theorem 1.1](../PeriodTheorem11.lean).

</details>

<a name="periodsaitopolarizations"></a>

<details>
<summary>The weight interval is a choice of presentation · <code>PeriodSaitoPolarizations</code></summary>

[Lean source](../PeriodSaitoPolarizations.lean) · [Supporting files](../PeriodSaitoPolarizations/)

`SharpPeriods.SaitoPolarizations.verified : Claims` proves an intrinsic necessary and sufficient criterion for a family of effective mixed structures on any stable geometric pair to have a graded-polarized realization. The chosen consecutive interval must contain all the weights. W must be parallel, F algebraic and transverse, and each intersection algebraic on every regular realization. Each weight grade must admit an integral polarization preserved along every Betti path.

The proof recovers integral polarizations from rational ones. Minimal integral scaling recovers exact path invariance when the forms lie on parallel positive real rays. The vanishing grades outside the given interval have canonical zero forms. Consequently ordinary realization and boundary admissibility are each independent of the effective weight interval chosen. The weights may exceed the cohomological degree, as they do for the first cohomology of a punctured curve.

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

In all degrees, a parallel, symmetric positive integral form exists
exactly when the Betti monodromy is finite. [Transport](../PeriodFiniteHodge/Transport.lean)
and [Invariant](../PeriodFiniteHodge/Invariant.lean) sum a lattice pairing over the
transports to one point per path component. [Bounds](../PeriodFiniteHodge/Bounds.lean)
proves finiteness in the converse direction by bounding integral
matrix entries. [RankOne](../PeriodFiniteHodge/RankOne.lean) applies the criterion
automatically in rank at most one.

For finite monodromy, [Filtration](../PeriodFiniteHodge/Filtration.lean) constructs the
algebraic subbundles for a single Hodge type (a,a), and
[Polarization](../PeriodFiniteHodge/Polarization.lean) realizes the form on the weight
quotient. [Results](../PeriodFiniteHodge/Results.lean) gives comparison for each choice
of a. In positive degree this construction exhibits a polarizable
structure on the local system. It does not identify such a choice with
the Hodge filtration induced by the original variety.

</details>

## Comparison of regular realizations

The [canonical comparison](#periodmixedglobal) transports specified mixed data. For independently given filtrations, check [preservation on Betti fibers](#periodperversemorphisms) before invoking strictness on sections. The [equivalence of categories](#periodmixedequivalence) fixes the smooth base, shift and weight indices.

<a name="periodmixedcomparison"></a>

<details>
<summary>Transport of specified mixed Hodge data · <code>PeriodMixedComparison</code></summary>

[Lean source](../PeriodMixedComparison.lean) · [Supporting files](../PeriodMixedComparison/)

`SharpPeriods.MixedComparison.verified` compares two regular-singular algebraic realizations of the same relative Betti system on a smooth stratum. The first carries a specified `HodgeBundles.Bifiltered` and a graded polarization. The unique algebraic comparison transports these data to the second realization. In particular the second satisfies `GeometricPeriods.Image.Graded`.

* [Cohomology](../PeriodMixedComparison/Cohomology.lean) proves that the comparison agrees on every cohomology class and preserves the integral lattice and its rational span.
* [Filtrations](../PeriodMixedComparison/Filtrations.lean) retains the weight steps, the entire descending Hodge filtration, the index offsets, and the induced steps. It proves weight stability and Griffiths transversality for the transported subbundles.
* [Polarization](../PeriodMixedComparison/Polarization.lean) expresses the data on the common Betti fibers. Equality in `Data` includes the specified grading, conjugations, bilinear polarizations and all the flags.
* [Retractions](../PeriodMixedComparison/Retractions.lean) and [Sections](../PeriodMixedComparison/Sections.lean) recover membership in a split algebraic subbundle from membership on complex fibers. [Strict](../PeriodMixedComparison/Strict.lean) proves that two prescribed systems of subbundles match strictly on every open exactly when the corresponding flags agree on every Betti fiber. Each matched pair of steps then has a unique isomorphism commuting with the inclusions.

The uniqueness claim for the graded polarization fixes the complete Betti data of the source. The result makes no claim that an unfiltered local system determines its own Hodge filtration, weight filtration, or polarization.

</details>

<a name="periodmixedglobal"></a>

<details>
<summary>Canonical comparison on a smooth Betti stratum · <code>PeriodMixedGlobal</code></summary>

[Lean source](../PeriodMixedGlobal.lean) · [Supporting files](../PeriodMixedGlobal/)

`SharpPeriods.MixedGlobal.verified : Claims` specializes filtered and derived comparison to the algebraic connection `GeometricGlobal.image P d`. The input consists of a relative pair with a stable Betti system, a regular-singular image of that system, a specified algebraic bifiltration, and specified graded Hodge structures satisfying the polarization and flatness laws. The canonical connection acquires the same mixed data.

The unique algebraic isomorphism respects the full left differential action, the integral lattice, and the analytic de Rham and cohomology sheaf maps, including their common shifts and the complexification of the rational comparison. For two preassigned bifiltrations, strictness is equivalent to equality of their Betti flags.

The proof uses [filtered comparison](#periodmixedcomparison), [analytic comparison](comparison.md#periodanalyticcomparison), and the [canonical image](periods.md#periodgeometricglobal). The transport result is conditional on the supplied mixed data. It does not construct a mixed Hodge structure from a bare relative local system.

</details>

<a name="periodfilteredaction"></a>

<details>
<summary>Filtered left differential modules on the canonical realization · <code>PeriodFilteredAction</code></summary>

[Lean source](../PeriodFilteredAction.lean) · [Supporting files](../PeriodFilteredAction/)

`SharpPeriods.FilteredAction.verified : Claims` combines the [mixed comparison certificate](#periodmixedglobal) and the [specialization theorem](boundary.md#periodspecializationcategory). For a given relative pair on a smooth stratum, supply an image with its derived comparison, a left action inducing its connection, a filtered left module structure, and a graded polarization. The theorem accepts either of the following regularity inputs.

* The underlying connection satisfies the algebraic regular-singular curve test.
* The actual modules on an open cover arise on strata of a specialization category satisfying `SpecializationCategory.Operations`. This route derives the curve test, including at infinity.

Then the canonical realization has a filtered left module structure with the same mixed data under the unique algebraic comparison. The comparison respects the original left action, Hodge and weight steps, index offsets, integral and rational structures, and sheaf and derived maps.

[Order](../PeriodFilteredAction/Order.lean) proves that the commutator definition of differential order agrees with the filtration by the number of derivations. [Modules](../PeriodFilteredAction/Modules.lean) upgrades Griffiths transversality to the full order law and identifies algebraic bifiltrations with filtered left actions. [Theorem](../PeriodFilteredAction/Theorem.lean) gives the comparison with both choices of regularity input.

The category hypothesis is a sufficient fragment of mixed Hodge module operations. The certificate does not assert the existence of those operations or the existence of polarized mixed data on arbitrary relative images.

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

* [Dual](../PeriodPerverseMorphisms/Dual.lean) and [Solutions](../PeriodPerverseMorphisms/Solutions.lean) algebraize a map
  of solution sheaves. [Derived](../PeriodPerverseMorphisms/Derived.lean) and [Perverse](../PeriodPerverseMorphisms/Perverse.lean)
  prove bijectivity in the derived category.
* [Layers](../PeriodPerverseMorphisms/Layers.lean) and [Bridge](../PeriodPerverseMorphisms/Bridge.lean) identify the map
  induced on ordinary higher direct images, with the original shift
  and scalar extension. [Stalks](../PeriodPerverseMorphisms/Stalks.lean) tests the square on all
  rational cohomology stalks. [Descent](../PeriodPerverseMorphisms/Descent.lean) proves that a
  flat algebraic map descends uniquely to the rational perverse layer
  exactly when it maps the rational Betti space into the rational
  Betti space at each point.
* [Intrinsic](../PeriodPerverseMorphisms/Intrinsic.lean) recovers the complex linear map on
  relative Betti cohomology from the rational sheaf morphism alone.
  [Mixed](../PeriodPerverseMorphisms/Mixed.lean) treats independently specified, indexed,
  graded-polarizable rational structures. A rational morphism lifts
  to a filtered algebraic one precisely when it preserves the weight
  and Hodge flags on the Betti fibers. Its image is strict there for
  both flags, their intersections and the induced steps on weight
  grades. The map acts on all algebraic sections by the recovered
  Betti map at every point.

This is a full faithfulness theorem on smooth strata. The two
systems can come from different pairs and different cohomological
degrees. In the mixed statement both filtrations are input data.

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

* [Intersection](../PeriodMixedStrictness/Intersection.lean) and [Fiber](../PeriodMixedStrictness/Fiber.lean) prove that
  taking the induced Hodge filtration commutes with evaluation at
  each complex point. Any vector in an intersection of a weight and
  Hodge step lifts locally to a section in their intersection. The
  proof descends through the weight flag using a [local splitting](../PeriodMixedStrictness/Vanishing.lean).
* [Graded](../PeriodMixedStrictness/Graded.lean) proves opposition on each quotient with
  respect to the real structure of the geometric lattice. The weight
  is twice the offset plus the length of the Hodge grading.
* [Opposition](../PeriodMixedStrictness/Opposition.lean), [Reduction](../PeriodMixedStrictness/Reduction.lean) and
  [Image](../PeriodMixedStrictness/Image.lean) prove strictness by constructing functorial
  complements and lifting through the weight filtration.
* [Morphism](../PeriodMixedStrictness/Morphism.lean) gives strictness for any rational linear
  map respecting both filtrations, including their intersections.
  [Comparison](../PeriodMixedStrictness/Comparison.lean) applies it to the common Betti system.

The one-way inclusions are essential when comparing independently
specified filtrations. [RationalHodge](#periodrationalhodge)
transports the given filtrations and polarizations to the canonical
bundle without requiring a second set of choices.

</details>

<a name="periodmixedstalks"></a>

<details>
<summary>Strict comparison of algebraic sections · <code>PeriodMixedStalks</code></summary>

[Lean source](../PeriodMixedStalks.lean) · [Supporting files](../PeriodMixedStalks/)

[`MixedStalks.verified`](../PeriodMixedStalks/Theorem.lean) extends the [comparison of mixed morphisms](#periodperversemorphisms) from Betti fibers to algebraic sections. The source and target may be two different regular realizations of two different geometric systems, with given compatible integer weight indices. A rational morphism has a unique strict filtered lift exactly when it preserves the weight and Hodge flags on every Betti fiber.

**What strictness means**

Take a weight step, a Hodge step, their intersection or an induced step on a weight grade. On every scheme stalk the image of the source step is the intersection of the target step with the whole image. The filtered image and its quotient in the target are free at every complex stalk.

On **every affine open** the same equality holds for algebraic sections. More precisely, a target section has a lift on the entire affine open in the specified source step if and only if it passes the image and filtration tests on every complex fiber of that open. On arbitrary opens the lift is local. In [exact sequences](../PeriodMixedStalks/Result.lean), the kernel of the following map can replace the whole image.

**Proof**

* [Local](../PeriodMixedStalks/Local.lean) proves a split injectivity criterion after reduction of a finite module modulo the maximal ideal. [Fiber](../PeriodMixedStalks/Fiber.lean) identifies the residue of a bundle stalk by evaluation on all dual germs.
* [Differentiation](../PeriodMixedStalks/Differentiation.lean) differentiates relations modulo the image of a horizontal map. [Free](../PeriodMixedStalks/Free.lean) proves that the stalk cokernel is free at a complex point. [Selector](../PeriodMixedStalks/Selector.lean) extends a partial inverse to a Zariski neighborhood of any scheme point.
* [Tests](../PeriodMixedStalks/Tests.lean) lifts intersections of direct summands from the residue field. [Strict](../PeriodMixedStalks/Strict.lean) and [Points](../PeriodMixedStalks/Points.lean) use this criterion and mixed Hodge strictness to identify the image at every stalk.
* [Extension](../PeriodMixedStalks/Extension.lean) clears denominators of vector bundle sections. [Affine](../PeriodMixedStalks/Affine.lean) and [Detection](../PeriodMixedStalks/Detection.lean) use local lifts and linear fiber tests to produce affine lifts.
* [Mixed](../PeriodMixedStalks/Mixed.lean) applies the result to the rational perverse comparison. Both mixed structures are supplied. The general exactness and horizontal image criteria also apply to vector bundles without Hodge data.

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

* A [bundle object](../PeriodMixedEquivalence/Objects.lean) has a regular left differential
  module with the rational perverse comparison, algebraic filtrations
  and rational graded Hodge data. Its morphisms are horizontal
  algebraic maps preserving the two filtrations and the rational
  structure.
* A [Betti object](../PeriodMixedEquivalence/Objects.lean) has indexed rational graded Hodge
  data satisfying the [subspace criteria](#periodmixedflags).
  Its morphisms are rational sheaf morphisms preserving the two
  subspace flags. They need not preserve integral lattices or be
  isometries for the chosen polarizations.

One [functor](../PeriodMixedEquivalence/Functors.lean) takes Betti fibers. Its inverse uses
the canonical regular realization of each relative direct image
and constructs its filtered left action. It recovers the prescribed
Betti data exactly. The [unit](../PeriodMixedEquivalence/Unit.lean) is the **unique** filtered
comparison inducing the identity on the rational local system.
The [counit](../PeriodMixedEquivalence/Counit.lean) is that identity. The lifts are
[strict](../PeriodMixedEquivalence/Strict.lean) on fibers, on scheme stalks and on sections
over affine opens. The diagram of derived comparison maps commutes.

This equivalence describes smooth objects with the specified
filtrations and graded polarizations. It does not define the
category of mixed Hodge modules on a singular base or assert that
every pair carries canonical mixed data.

</details>

<a name="periodmixedinverseimage"></a>

<details>
<summary>Inverse images of specified smooth mixed structures · <code>PeriodMixedInverseImage</code></summary>

[Lean source](../PeriodMixedInverseImage.lean) · [Supporting files](../PeriodMixedInverseImage/)

`SharpPeriods.MixedInverseImage.verified : Claims` includes the
[transverse specialization certificate](boundary.md#periodtransversespecialization).
The inverse image comparison applies to any morphism between smooth complex bases
with compatible transport of their specified stable relative Betti systems.
Neither flatness of the morphism nor triviality of the bundles is required.

* [Comparison](../PeriodMixedInverseImage/Comparison.lean) compares any two regular-singular
  realizations. `global` uses the constructed
  `GeometricGlobal.image` on both sides. A single unique isomorphism
  from the categorical inverse image respects the periods and connections.
  Every supplied graded-polarizable bifiltration gives a bifiltration
  on the target, including the quotient steps and Griffiths transversality.
* [Subbundle](../PeriodMixedInverseImage/Subbundle.lean), [Categorical](../PeriodMixedInverseImage/Categorical.lean) and
  [Strict](../PeriodMixedInverseImage/Strict.lean) construct actual subbundles of the algebraic
  target. For two given flags their Betti fibers correspond if and only
  if each step is the categorical inverse image, by a unique isomorphism
  commuting with the inclusions. This uses local retractions and
  evaluation at complex points to enforce the subbundle condition on
  the entire scheme.
* [Grade](../PeriodMixedInverseImage/Grade.lean) and [Polarization](../PeriodMixedInverseImage/Polarization.lean) transfer
  the summands, conjugations and polarizations on the weight quotients,
  including their local constancy on flat sections. This transfer is
  unique for the given comparison and prescribed source data. Rational
  structures and integral scaling are preserved when the comparison
  respects the rational or integral lattice, respectively.
* [Integral](../PeriodMixedInverseImage/Integral.lean) and [BaseChange](../PeriodMixedInverseImage/BaseChange.lean)
  prove integral compatibility for the canonical map of actual fibers
  of a pulled-back pair. `canonical` uses a pulled-back family satisfying
  the same finiteness and stability requirements as the original.
  It makes no claim that formation of a nonproper derived direct
  image commutes with arbitrary base change.
* On each affine window representing a smooth effective principal
  divisor, `Nearby` identifies the supported grade at 1 with the
  actual target sections, with all its weight and Hodge subbundles.
  The Hodge index on the target is one higher than the index on the
  graph. `divisor` converts an arbitrary such smooth quotient of the
  ring of an affine open into the required window.

Existence of the unfiltered geometric realization and of the
specialization filtration is proved independently. Mixed Hodge data on
the original realization are supplied. No choice of them is inferred
from the unfiltered local system.

</details>

<a name="periodmixedlanguage"></a>

<details>
<summary>Theorem 1.1 with prescribed mixed Hodge data · <code>PeriodMixedLanguage</code></summary>

[Lean source](../PeriodMixedLanguage.lean) · [Supporting files](../PeriodMixedLanguage/)

[`MixedLanguage.verified`](../PeriodMixedLanguage/Theorem.lean) proves two different
independence statements. Both use the actual rational perverse layer
of the relative direct image on a smooth stratum.

* For any condition on indexed rational Betti flags and graded
  polarizations, [the individual scalar generators agree](../PeriodMixedLanguage/Graphs.lean).
  One definition ranges over filtered regular algebraic realizations
  with those data. The other uses the canonical period bundle and
  the [Betti criteria](#periodmixedflags).
  [Recovery](../PeriodMixedLanguage/Recover.lean) preserves the specified data. On reading
  an algebraic module, [normalization](../PeriodMixedLanguage/Normalize.lean) uses the actual
  induced filtration even outside the finite range of a grade.
* Keep the scalar periods of [intrinsic de Rham sections](../PeriodMixedLanguage/Intrinsic.lean)
  on locally trivial smooth affine absolute families. Adjoin **any**
  collection of individual graphs from regular perverse realizations,
  including an arbitrary selection with mixed Hodge data. The
  [definable sets, sharp filtrations and Theorem 1.1](../PeriodMixedLanguage/Intermediate.lean)
  are unchanged. This result has no hypothesis of a mixed realization
  for every pair.

[Bijectivity of integration](comparison.md#periodalgebraicbundleintrinsic)
identifies the intrinsic smooth generators one by one with the
[small smooth absolute language](periods.md#periodgeometricproducts).
It already defines all the period graphs. The regular comparison
bounds the additional generators by the full geometric language.
All these assertions allow real parameters.

The result does not assert equality of the *primitive graphs* of
every intermediate language, or the existence of geometric weight
and Hodge filtrations for arbitrary singular pairs.

</details>

## Constructing filtrations from comparison maps

Start with a [single flat presentation](#periodsaitopresentations). For [several maps](#periodsaitodiagrams), test the combined kernel when their images span the unknown space, or the combined image when the maps separate points. In each case the test asks for a mixed substructure in a known direct sum.

<a name="periodmixedsubobjects"></a>

<details>
<summary>Substructures and strictness · <code>PeriodMixedSubobjects</code></summary>

[Lean source](../PeriodMixedSubobjects.lean) · [Supporting files](../PeriodMixedSubobjects/)

`MixedSubobjects.verified` characterizes a subspace carrying the induced mixed Hodge structure by stability under a canonical family of projections. The two Hodge flags are opposed on each weight grade. Projection onto a Hodge step uses the complementary sum of intersections of weight steps with steps of the opposite flag.

The criterion proves closure under sums, intersections, images and inverse images. The interval result gives opposition on the quotient and compatible lifts from successive weight grades. The retraction to a weight step preserves all substructures. A map of type `(−t,−t)` is strict on the simultaneous intersection of either Hodge flag with the weight filtration of any substructure. These results apply to the limiting structures on nearby and vanishing cycles.

</details>

<a name="periodmixedproducts"></a>

<details>
<summary>When finitely many comparisons determine both filtrations · <code>PeriodMixedProducts</code></summary>

[Lean source](../PeriodMixedProducts.lean) · [Supporting files](../PeriodMixedProducts/)

`SharpPeriods.MixedProducts.verified : Claims` takes a full integral lattice with no filtrations. It receives rational maps from known mixed structures whose images span the space. It maps rationally to known mixed structures by a family whose common kernel is zero. Each family is finite, with no uniformity assumptions on the spaces or weights.

A compatible mixed structure exists if and only if every composite between the known spaces respects the mixed structures. Either family uniquely determines the answer. At each weight and Hodge index both formulas hold, by summing images on one side and intersecting inverse images on the other. Effectivity and integral graded polarizability descend from either side. The injection proof adds the graded polarizations and restricts the sum up to a positive integer multiple. The surjection proof also uses orthogonal complements.

This result is about rational mixed Hodge structures. It does not require the maps to preserve the integral lattices.

</details>

<a name="periodsaitopresentations"></a>

<details>
<summary>When a Betti presentation determines both filtrations · <code>PeriodSaitoPresentations</code></summary>

[Lean source](../PeriodSaitoPresentations.lean) · [Supporting files](../PeriodSaitoPresentations/)

`SharpPeriods.SaitoPresentations.verified : Claims` takes stable scheme pairs over the same smooth base. For a flat injection the exact criterion is rationality of the arrow and mixed opposition on its image in the known fibers. For a flat surjection use its kernel in the known fibers. Either criterion constructs the missing rational mixed structure. Any mixed structure compatible with the arrow coincides with this one. The formulas are inverse images under the injection and direct images under the surjection.

In a Betti exact sequence, a neighboring morphism of known mixed systems supplies the criterion for a kernel or cokernel. For a Betti factorization of a mixed morphism into a rational surjection followed by a rational injection, the intermediate pair receives a unique structure from both sides. These constructions inherit transverse variation, parallel grade polarizations and boundary admissibility from a known side if the receiving cohomological degree is at least the degree on that side.

When both ordinary variations exist, the pointwise version of boundary transfer requires no flatness or common weight interval. The existence of suitable presentations for arbitrary algebraic pairs is a separate question.

</details>

<a name="periodsaitopreimages"></a>

<details>
<summary>Ranks in a family of mixed inverse images · <code>PeriodSaitoPreimages</code></summary>

[Lean source](../PeriodSaitoPreimages.lean) · [Supporting files](../PeriodSaitoPreimages/)

`SharpPeriods.SaitoPreimages.verified : Claims` proves that any finite intersection of inverse images of the same simultaneous weight and Hodge step is an algebraic subbundle of locally constant rank. The target pairs carry effective ordinary variations. The source is a stable pair with a mixed structure on each fiber. Each flat map is a mixed morphism there. It is unnecessary to assume that the maps are injective, even jointly, or that the source already forms a variation.

A single additional constraint gives an upper bound on nearby ranks. Symmetry of Hodge numbers on the image of the combined map supplies the complementary bound. The kernel contribution cancels from the dimension identity. Independent algebraic columns then lift every constrained fiber vector to a constrained section.

</details>

<a name="periodsaitodiagrams"></a>

<details>
<summary>Canonical filtrations and both boundary tests from a Betti diagram · <code>PeriodSaitoDiagrams</code></summary>

[Lean source](../PeriodSaitoDiagrams.lean) · [Supporting files](../PeriodSaitoDiagrams/)

`SharpPeriods.SaitoDiagrams.verified : Claims` considers an arbitrary stable geometric pair over a smooth base. Its flat rational comparisons with known families can be jointly generating or jointly separating. No individual map has to be surjective or injective.

* For a jointly generating family there is a compatible mixed structure exactly when the combined kernel is a mixed subobject of the known direct sum on each fiber.
* For a jointly separating family the analogous condition is on the combined image in the known direct sum.
* With both families, the exact criterion is that every composite between known fibers be a mixed morphism.

The unknown pair is supplied without filtrations. The resulting structure is unique among all mixed structures compatible with either family. The formulas for W and F are sums of images and intersections of inverse images. From ordinary graded-polarized realizations on one side Lean constructs the realization of the pair in every effective interval containing its weights. Admissibility on one side gives **both** boundary conditions on the whole smooth base. No bound by the cohomological degree, common input interval, further stratification or test on the unknown pair is necessary. The separate conclusion in the more restrictive `DeligneStrata.Variation` convention includes its bound by cohomological degree.

For generation, horizontal images locally generate the sections of the joint steps. Hodge symmetry gives constant ranks. On each grade the polarization is induced by the lift orthogonal to the kernel. For separation, partial intersections are algebraic subbundles by [`PeriodSaitoPreimages`](#periodsaitopreimages). Each grade receives a sum of pulled back polarizations. Primitive integral normalization respects path transport on either side. Finally [`PeriodSaitoJoint`](#periodsaitojoint) supplies the disc theorem.

The statement does not assert existence of such a geometric presentation for every pair.

</details>

<a name="periodsaitodescent"></a>

<details>
<summary>Descent for pointwise mixed structures · <code>PeriodSaitoDescent</code></summary>

[Lean source](../PeriodSaitoDescent.lean) · [Supporting files](../PeriodSaitoDescent/)

`SharpPeriods.SaitoDescent.verified` applies to any stable geometric pairs. A compatible comparison that is a mixed morphism on each rational stalk identifies both flags by strictness. On a proper surjective étale cover, an admissible graded-polarizable realization of the source structures yields one of the specified target structures. The target comparison need not be supplied. The proof uses the trace of the grade polarizations.

With maps covering only a dense open, the graded-polarizable variation on the target must already be known. The theorem then proves both boundary tests there from the admissibility of the source systems, including on discs missing that open.

</details>

## Existence of relative monodromy

For quasi-unipotent transport, compute the [logarithm per turn](#periodadmissiblelog) and apply the [finite test for existence](#periodadmissibleweights) to the original weights. If the logarithm vanishes on each grade, existence is equivalent to its [lowering weights by at least two](#periodadmissiblegraded).

<a name="periodrelativemonodromy"></a>

<details>
<summary>Relative monodromy over commutative rings · <code>PeriodRelativeMonodromy</code></summary>

[Lean source](../PeriodRelativeMonodromy.lean) · [Supporting files](../PeriodRelativeMonodromy/)

`SharpPeriods.RelativeMonodromy.verified` proves existence and uniqueness of the relative monodromy filtration for a nilpotent endomorphism when the initial finite weight filtration admits commuting projections. It allows arbitrary nondecreasing integer centers. In a second result, functoriality and uniqueness hold between any two objects having relative filtrations, without requiring projections.

- `Centered` constructs the centered filtration using the images under powers of N of kernels of higher powers. It proves finite bounds, the degree shift by two and the opposite-grade identities.
- `Weight` takes a sum over initial weight steps of their intersections with shifted centered steps. Commuting projections isolate each successive weight quotient.
- `Relative` verifies the defining axioms and constructs the maps on double-graded subquotients. Each power of N is a bijection from the grade as far above the specified center to the grade equally far below it.
- `Unique` proves preservation by every additive map respecting the initial weights and commuting with N. The proof improves a finite bound on the shift, by induction on the weight and descending induction on the degree. The identity map gives uniqueness.

The existence proof makes a specific splitting hypothesis. General relative filtrations need not exist. On the graph-specialization grades of a smooth mixed realization the required projections are obtained from the coefficient flags.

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

[The theorem](../PeriodAdmissibleWeights/Theorem.lean) characterizes existence by at most
$l\max(n-1,0)$ submodule inclusions. It works over a commutative
ring. In finite-dimensional rational vector spaces the operations
are sums, intersections, images and inverse images of linear maps.
There is no requirement for a splitting commuting with $N$.

Suppose the current filtration on $X=W_i$ is $P$. Start with the
zero filtration on $W_0$. Write $Y=W_{i+1}$, $c=c_i$. Test

$$X\cap N^rY \ \subseteq\ P_{c-r-1}+N^r X \qquad(0\lt r\lt n).$$

[Equivalently](../PeriodAdmissibleWeights/Lift.lean), every element of $Y/X$ killed by
$N^r$ has a representative $u\in Y$ with $N^r u\in P_{c-r-1}$.
For each $a$ let $s=\max(0,a-c+1)$ and put
$B_a=Y\cap (N^s)^{-1}P_{a-2s}$. Take the new filtration to be

$$P_k'=\sum_{0\le j\lt n}N^j B_{k+2j}.$$

The [recursion](../PeriodAdmissibleWeights/Tower.lean) uses only $N,W,c$ and also makes
sense when a test fails. If every test passes, it
[preserves the preceding steps](../PeriodAdmissibleWeights/Intersection.lean) and the
last step [satisfies the relative axioms](../PeriodAdmissibleWeights/Relative.lean).
Conversely, the graded isomorphisms force the
[primitive lifts](../PeriodAdmissibleWeights/Primitive.lean), and the recursion
[recovers every intersection](../PeriodAdmissibleWeights/Recover.lean) $W_i\cap M_k$.
The [failure criterion](../PeriodAdmissibleWeights/Criterion.lean) gives a vector and a
bounded power witnessing nonexistence. Even before the tests,
the recursion is [natural for maps](../PeriodAdmissibleWeights/Covariance.lean) preserving
the initial data.

For a particular variation, the inclusions have to be proved
for its monodromy and its weight filtration. Quasi-unipotence
by itself supplies the nilpotence bound only.

</details>

<a name="periodadmissiblescalars"></a>

<details>
<summary>Changing coefficients in the relative monodromy criterion · <code>PeriodAdmissibleScalars</code></summary>

[Lean source](../PeriodAdmissibleScalars.lean) · [Supporting files](../PeriodAdmissibleScalars/)

[Theorem](../PeriodAdmissibleScalars/Theorem.lean) proves that extension of the coefficient field
preserves and reflects the existence of the relative filtration. Each
step is the span of the image of the corresponding step over the
original field. Its preimage is that original step.

[Contraction](../PeriodAdmissibleScalars/Contraction.lean) and [Reconstruction](../PeriodAdmissibleScalars/Reconstruction.lean)
use compatible bases of the two finite-dimensional spaces. The degree
of the field extension may be infinite. Applying linear functionals to
the coefficients produces additive maps in the opposite direction.
They preserve the weights and commute with the operators. This proves
descent even for the individual obstruction tests and the intermediate
stages of the formula in [Expansion](../PeriodAdmissibleScalars/Expansion.lean).

The closed declaration is `SharpPeriods.AdmissibleScalars.verified`.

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

The proofs [evaluate rational formal series](../PeriodAdmissibleLog/Evaluation.lean) at
nilpotent elements of any unital associative rational algebra. Both
[finite inverse identities](../PeriodAdmissibleLog/Inverse.lean) hold. No analytic branch
of a matrix logarithm is chosen.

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

[Perturb](../PeriodAdmissibleOperator/Perturb.lean) shows that changing the degree −2 symbol by a
nonzero scalar and adding terms of lower degree preserves both graded
isomorphism conditions. Apply this first to the logarithm and then to
the inverse exponential. [Lefschetz](../PeriodAdmissibleOperator/Lefschetz.lean) also handles
positive ramification and reversal of orientation.
[Maps](../PeriodAdmissibleOperator/Maps.lean) compares the normalized logarithms under additive
maps between different coefficient fields.

The closed declaration is `SharpPeriods.AdmissibleOperator.verified`.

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

[Generator](../PeriodAdmissibleBetti/Generator.lean) reduces the condition on the whole
punctured disc to the test on one turn at any base point. A loop of
nonzero winding tests the same condition. [Analytic](../PeriodAdmissibleBetti/Analytic.lean)
includes every nonconstant holomorphic change of parameter fixing
zero, on sufficiently small discs. [Boundary](../PeriodAdmissibleBetti/Boundary.lean) treats
a holomorphic germ in a locally finite-type complex scheme meeting
the smooth stratum arbitrarily near the puncture. Its lift is unique
and the criterion is independent of the radius.

[Pure](../PeriodAdmissibleBetti/Pure.lean) proves the condition for a single nonzero weight
grade. In the general criterion the weight filtration is input and
the subspace inclusions still have to hold. The other condition on the
Hodge filtration in the logarithmic extension is separate.

The closed declaration is `SharpPeriods.AdmissibleBetti.verified`.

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

[An example](../PeriodAdmissibleGraded/Plane.lean) takes $N(a,b)=(b,0)$ on $\mathbb Q^2$
with the kernel of $N$ as the first nonzero weight. There is
no commuting projection onto the kernel. With labels $0,d$
and $d\ge0$, relative monodromy exists exactly for $d\ge2$.
Thus a nonsplit extension can satisfy the criterion. For
$d=1$ even square-zero monodromy and triviality on the grades
do not suffice. This example is linear algebra and makes no
claim of geometric origin.

</details>

## Tate and rationally split variations

For [Hodge–Tate data](#periodadmissibletate), the relative monodromy filtration is the original weight filtration. Freeness must still be proved, for example using an [adapted logarithmic frame](#periodlogarithmicflags). In any Hodge type, [rational Hodge retractions](#periodsaitosplit) onto all weight steps on each fiber suffice for both tests.

<a name="periodtatevariation"></a>

<details>
<summary>Constructing a polarized mixed Tate variation · <code>PeriodTateVariation</code></summary>

[Lean source](../PeriodTateVariation.lean) · [Supporting files](../PeriodTateVariation/)

[`SharpPeriods.TateVariation.verified`](../PeriodTateVariation/Theorem.lean) concerns a geometric pair in any degree. Begin with parallel rational weight steps. [Grade.lean](../PeriodTateVariation/Grade.lean) constructs transport of their quotients before choosing a polarization. Finite monodromy on each quotient is necessary and sufficient for parallel positive integral forms there. [Pairing.lean](../PeriodTateVariation/Pairing.lean) obtains one by summing over the finite orbit of a lattice pairing on each path component. A mixed system can have infinite monodromy even when every graded quotient has finite monodromy.

[Flags.lean](../PeriodTateVariation/Flags.lean) tests a Hodge filtration at the two cuts around each Tate type. [Polarization.lean](../PeriodTateVariation/Polarization.lean) constructs the rational graded-polarizable system. It satisfies the relative monodromy condition on all meromorphic discs. The Hodge filtration still has to vary holomorphically, be algebraic and satisfy transversality for acceptance on a regular realization. The construction alone does not establish boundary freeness.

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

The argument also applies to an individual geometric loop preserving
the pure decomposition of each grade. [Isometry](../PeriodAdmissibleTate/Isometry.lean) uses
positivity separately on each summand to kill a unipotent graded
isometry. [Finite](../PeriodAdmissibleTate/Finite.lean) applies this to a uniform power of
the geometric transport. [Spaced](../PeriodAdmissibleTate/Spaced.lean) gives the exact
weight-drop test, including when the labels are adjacent.

The closed declaration is `SharpPeriods.AdmissibleTate.verified`.
This proves the relative monodromy condition. Extension of the
Hodge filtration and freeness of the double grades are separate.

</details>

<a name="periodkashiwaratate"></a>

<details>
<summary>Admissibility and the mixed Hodge limit for Tate variations · <code>PeriodKashiwaraTate</code></summary>

[Lean source](../PeriodKashiwaraTate.lean) · [Supporting files](../PeriodKashiwaraTate/)

[The theorem](../PeriodKashiwaraTate/Theorem.lean) concerns any accepted graded-polarizable rational variation of Hodge–Tate type on a smooth stable geometric pair. The original weights are even and all non-diagonal Hodge components of each grade vanish. On any meromorphic arc and in any unipotent chart, admissibility is equivalent to existence of the unique mixed Hodge limit with the original weight steps as mixed substructures. It is also equivalent to each original grade still having its single Hodge step at half its weight. No graded limit assumption is needed.

[Monodromy](../PeriodKashiwaraTate/Monodromy.lean) proves that the relative monodromy weights equal the original weights. [Ranks](../PeriodKashiwaraTate/Ranks.lean) uses local freeness to transport the vanishing of the higher Hodge steps to the limit. [Opposition](../PeriodKashiwaraTate/Opposition.lean) proves opposition of the induced flags. [Limit](../PeriodKashiwaraTate/Limit.lean) uses Hodge-number symmetry in the converse direction.

The quantifiers include any number of weight grades. Local freeness is a genuine condition on the extension. For [moving marked lines](curves.md#periodmarkedadmissibility) the two tests hold unconditionally.

</details>

<a name="periodlogarithmicrows"></a>

<details>
<summary>Algebraicity and the canonical extension of logarithmic period frames · <code>PeriodLogarithmicRows</code></summary>

[Lean source](../PeriodLogarithmicRows.lean) · [Supporting files](../PeriodLogarithmicRows/)

[The checked result](../PeriodLogarithmicRows/Theorem.lean) applies to any smooth stable algebraic pair with a [Betti basis](../PeriodLogarithmicRows/Frame.lean) obeying the logarithmic transport law of regular units. It applies independently to every regular realization. The basis comes from global algebraic sections, and every subset spans an algebraic subbundle.

On an arbitrary meromorphic arc the actual basis rows span the normalized Deligne lattice, with nilpotent residue and no ramification. On the covering half-plane the period matrix factors into a triangular matrix of logarithms times a constant invertible matrix. Removing the monodromy leaves a holomorphic invertible factor at zero. The [germ comparison](../PeriodLogarithmicRows/Germ.lean) and [lattice theorem](../PeriodLogarithmicRows/Existence.lean) work in an arbitrary algebraic chart. The transport law is a hypothesis here. It is verified for the scheme of a moving marked punctured line.

</details>

<a name="periodlogarithmicflags"></a>

<details>
<summary>Admissibility in a logarithmic frame · <code>PeriodLogarithmicFlags</code></summary>

[Lean source](../PeriodLogarithmicFlags.lean) · [Supporting files](../PeriodLogarithmicFlags/)

[The theorem](../PeriodLogarithmicFlags/Theorem.lean) proves the freeness of all double grades in Deligne's lattice on every meromorphic curve for two flags adapted to the same logarithmic frame in an accepted mixed system. In the Tate case with two consecutive possible Hodge indices, a rational weight system with bounded graded transport and a compatible Hodge flag suffice. The result constructs the algebraic variation and proves both boundary conditions.

[Generic](../PeriodLogarithmicFlags/Generic.lean) identifies the actual meromorphic subspaces of sections from the specialized Betti vectors, by uniqueness on a punctured neighborhood. [Adapted](../PeriodLogarithmicFlags/Adapted.lean) transports the two filtrations into a common basis of the normalized lattice. [Width](../PeriodLogarithmicFlags/Width.lean) proves Griffiths transversality and supplies the relative monodromy filtration in the Tate case.

</details>

<a name="periodlogarithmiclimit"></a>

<details>
<summary>Deligne specialization and the Betti limit · <code>PeriodLogarithmicLimit</code></summary>

[Lean source](../PeriodLogarithmicLimit.lean) · [Supporting files](../PeriodLogarithmicLimit/)

[The theorem](../PeriodLogarithmicLimit/Theorem.lean) identifies both specializations of the filtered left module of a marked affine line with the limiting mixed Hodge structure on its actual relative cohomology. It works in every realization, on every meromorphic germ in every chart. On sufficiently small discs it gives fundamental solutions. For each solution and every positive power covering it gives a unipotent chart and proves the comparison in every such chart.

[Ramification](../PeriodLogarithmicLimit/Ramification.lean) proves that the normalized residue is the covering degree times the unramified logarithmic residue. [Generic](../PeriodLogarithmicLimit/Generic.lean) computes the specialization of any subset of a logarithmic period frame, transported back by the horizontal comparison. [Filtrations](../PeriodLogarithmicLimit/Filtrations.lean) applies this formula to the integrated basis and identifies all the integer Hodge steps and the weight steps. In particular the [rational splitting test](../PeriodMarkedLimit/Leading.lean) applies to the limiting filtration of the canonical extension.

</details>

<a name="periodsplitsymmetry"></a>

<details>
<summary>Geometric symmetries and rational splitting · <code>PeriodSplitSymmetry</code></summary>

[Lean source](../PeriodSplitSymmetry.lean) · [Supporting files](../PeriodSplitSymmetry/)

[Theorem](../PeriodSplitSymmetry/Theorem.lean) proves that a weight step of a rational mixed Hodge structure splits when it is the kernel of a mixed endomorphism. The complementary space is its image. The canonical projection preserves the Hodge filtration by strictness. Rational lifts through the square of the endomorphism prove rationality. [Morphisms](../PeriodSplitSymmetry/Morphisms.lean) and [Subquotient](../PeriodSplitSymmetry/Subquotient.lean) give functoriality and inheritance across injections and surjections.

For an algebraic pair with pure ambient and marked cohomology, the lower weight is the kernel of forgetting the marking. [Cycle](../PeriodSplitSymmetry/Cycle.lean) proves that any pair map fixing the marking pointwise acts trivially on this kernel in every degree. [Geometric](../PeriodSplitSymmetry/Geometric.lean) proves splitting if the corresponding absolute operator has no fixed vectors on the image of relative cohomology. The result also applies to a finite marked set, independently of a scheme structure on that set.

</details>

<a name="periodweightretractions"></a>

<details>
<summary>Rational retractions onto weight steps · <code>PeriodWeightRetractions</code></summary>

[Lean source](../PeriodWeightRetractions.lean) · [Supporting files](../PeriodWeightRetractions/)

[Theorem](../PeriodWeightRetractions/Theorem.lean) packages four ingredients for the boundary test on split mixed structures. Strictness makes a rational Hodge retraction onto a weight step unique. The set of rational matrices on a full Betti lattice is countable. On a connected, locally connected, locally compact Hausdorff space the unique retractions of a continuously generated family with locally constant ranks are constant in a fixed trivialization. [Countable](../PeriodWeightRetractions/Countable.lean) uses the Baire theorem on the complement of the interiors of the fibers.

[Dimension](../PeriodWeightRetractions/Dimension.lean) observes that neither of the two intersection ranks with the image and kernel can decrease at the center. Their sum already equals the whole Hodge rank and hence neither can increase. [Relative](../PeriodWeightRetractions/Relative.lean) uses a projection commuting with the nilpotent operator at each cut to prove existence of the relative monodromy filtration.

</details>

<a name="periodsaitosplit"></a>

<details>
<summary>A boundary theorem for split variations of any Hodge type · <code>PeriodSaitoSplit</code></summary>

[Lean source](../PeriodSaitoSplit.lean) · [Supporting files](../PeriodSaitoSplit/)

[Theorem](../PeriodSaitoSplit/Theorem.lean) applies to a graded-polarized mixed variation on the actual Betti lattice of any pair on a smooth stable base. Suppose each weight step admits a rational retraction preserving the Hodge filtration at each point. Both boundary tests hold, and every meromorphic disc has the unique mixed Hodge limit in every unipotent chart. There is no condition on the variation of the chosen splittings and no assumption of finite monodromy on the pure grades.

[Stalk](../PeriodSaitoSplit/Stalk.lean) identifies the ordinary rational mixed Hodge structure, using opposition on exactly the specified integer weights. [Rigid](../PeriodSaitoSplit/Rigid.lean) obtains one projector in the horizontal frame over the upper half-plane. [Residue](../PeriodSaitoSplit/Residue.lean) proves that the projector commutes with deck transport and the logarithm. [Extension](../PeriodSaitoSplit/Extension.lean) and [Admissible](../PeriodSaitoSplit/Admissible.lean) establish local freeness of the double grades and relative monodromy. The [retraction lemmas](#periodweightretractions) explain how the pointwise choices yield a constant matrix.

The hypothesis concerns every ordinary fiber. General geometric mixed structures need not split over the rationals.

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

**Harmonic metric**

[Metric](../PeriodSchmidNorm/Metric.lean) identifies the self-adjoint operators $A,B$ satisfying $H_x=HA,\ H_y=HB$ and proves $\Delta H=H(A^2+B^2)$. [Pairing](../PeriodSchmidNorm/Pairing.lean) handles the real part of the Hermitian form. [Energy](../PeriodSchmidNorm/Energy.lean) uses the disc estimate for the grading to bound the vertical logarithmic derivative of the squared length of a flat vector by a constant times $1/y$.

**Comparison on a chain**

[Calculus](../PeriodSchmidNorm/Calculus.lean), [Transport](../PeriodSchmidNorm/Transport.lean), [Equation](../PeriodSchmidNorm/Equation.lean) and [Chain](../PeriodSchmidNorm/Chain.lean) compute the derivatives after removing horizontal monodromy with $U=\exp(-xN)$. The metric $U^* H U$ is periodic.

[Weights](../PeriodSchmidNorm/Weights.lean) uses $c_0=1$ and $c_i=c_{i-1}/(i(k+1-i))$ for $1\le i\le k$. Put

$$L=\sum_{i=0}^k c_i y^{2i-k}\Vert U N^iv\Vert _{H(z)}^2 .$$

[Square](../PeriodSchmidNorm/Square.lean) computes the adjoint of the shift along the chain for this weighted pairing. Its commutator cancels the second derivative of the logarithm of the weights. [Sum](../PeriodSchmidNorm/Sum.lean) writes $\Delta L$ as a sum of two squared norms. Cauchy–Schwarz gives $|\nabla L|^2\le L\Delta L$, hence $\log L$ is subharmonic when $v\ne0$.

**Maximum on the cylinder**

[Logarithm](../PeriodSchmidNorm/Logarithm.lean) and [Cylinder](../PeriodSchmidNorm/Cylinder.lean) subtract $\delta(y+\log y)$ from $\log L$. The new function has strictly positive Laplacian. Its vertical derivative is nonpositive above a finite height by the energy bound. It attains its maximum at height one because periodicity identifies the two vertical sides. Taking arbitrarily small positive $\delta$ gives the same upper bound for $\log L$. [Uniform](../PeriodSchmidNorm/Uniform.lean) bounds each nonnegative summand and recovers the stated power of $y$.

</details>

<a name="periodschmidmatrix"></a>

<details>
<summary>Compactness of the rescaled Hodge decomposition · <code>PeriodSchmidMatrix</code></summary>

[Lean source](../PeriodSchmidMatrix.lean) · [Supporting files](../PeriodSchmidMatrix/)

`SharpPeriods.SchmidMatrix.verified` packages the growth estimate on the centered monodromy filtration, compactness of the projections, and the limit of the form.

The hypotheses in `compact` supply an equivariant Hodge grading on the upper half-plane and integer weights of sum zero. Each coordinate vector belongs to its assigned step of the centered monodromy filtration. At height $t^2$, the Hodge metric is $QJ(t)$, where the orthogonal projections making up the decomposition are self-adjoint for $Q$ and $J(t)$ acts on component $i$ by $(-1)^i$. The result provides a nontrivial filter tending to infinity along which all rescaled projections converge to a decomposition. The limiting Hodge metric is positive definite and the limiting degree operator is self-adjoint for the graded form.

- `Centered` extends the nilpotent-chain bound to the whole monodromy filtration by induction on sums of vectors.
- `Entries` and `Projectors` bound each entry of a signed orthogonal projection, paired with the rescaled form, by two diagonal entries of the rescaled Hodge metric.
- `Limits` obtains simultaneous limits by compactness of closed disks along a common ultrafilter. Summing the components forces the matrix entries of $Q$ with negative weight sum to vanish. The rescaled form converges along the full ray to the matrix retaining the entries with weight sum zero.
- `Positive` uses the constant determinant and the adjugate to recover limits of the projections. Positive semidefiniteness passes to the limit, and invertibility gives positive definiteness.
- `Pieces` passes the decomposition equations and adjoint identities to the limit.

The theorem makes no uniqueness claim for the limiting projections. Constructing the grading and checking equivariance and weight conditions for a given variation are separate steps.

</details>

<a name="periodschmidsplit"></a>

<details>
<summary>Linear algebra of the pure limit · <code>PeriodSchmidSplit</code></summary>

[Lean source](../PeriodSchmidSplit.lean) · [Supporting files](../PeriodSchmidSplit/)

`SharpPeriods.SchmidSplit.verified` concerns a finite Hodge decomposition with positive signed metric and two opposite adjoint endomorphisms A and B. They act in adjacent degrees in opposite directions, with bracket 2(A−B). A trace calculation forces their diagonal blocks to commute. Twice the Hodge grading minus the diagonal part of A then commutes with both operators.

On a common weight space embedded into the respective k-eigenspaces, assume this last operator intertwines with the same action on the source. Successively eliminating the extreme Hodge components proves that the pulled-back flags at p and p−k are complementary. This is the algebraic part of the rescaling argument.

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

The hypotheses here include convergence of the rescaled projections and positivity of the limit metric. The conclusion is opposition on the original, possibly unsplit, weight filtration. No splitting of the Hodge filtration is used.

</details>

<a name="periodschmidgeometric"></a>

<details>
<summary>The geometric period map after untwisting · <code>PeriodSchmidGeometric</code></summary>

[Lean source](../PeriodSchmidGeometric.lean) · [Supporting files](../PeriodSchmidGeometric/)

`SharpPeriods.SchmidGeometric.verified` compares the actual polarized quotient of a mixed geometric variation with the upper and lower Hodge flags in the rescaling argument. The proof uses the relative cohomology local system of the given pair, its integral lattice and its graded polarization. It proves constancy of Betti conjugation in horizontal coordinates, identifies the induced exponential with the deck action on the power cover and computes the offset from the radius of the disc.

Along the imaginary axis the holomorphic and conjugate steps approach the two flags with opposite imaginary logarithms. The comparison applies to an accepted system in each meromorphic chart with unipotent residue labels.

</details>

<a name="periodschmidpure"></a>

<details>
<summary>The pure limit on a punctured disc · <code>PeriodSchmidPure</code></summary>

[Lean source](../PeriodSchmidPure.lean) · [Supporting files](../PeriodSchmidPure/)

`SharpPeriods.SchmidPure.verified` proves opposition of the limiting flags on every grade of the monodromy filtration for a polarized complex variation in flat coordinates. The inputs include a unipotent deck operator, its weight grading, and two horizontal flags of complementary dimensions which admit rapidly convergent untwisted lifts. Compactness, polarization of the rescaled limit, and opposition follow in Lean. The unipotent isometry has skew-adjoint nilpotent logarithm by the finite logarithm formula.

This group proves the opposition conclusion needed for a limiting mixed Hodge structure. It does not assert the full SL₂-orbit theorem or polarization on primitive parts.

</details>

## From pure grades to a mixed limit

[Kashiwara’s reduction](#periodkashiwaralimit) assembles opposition on the original weight grades into opposition for the relative monodromy weights. For the converse, [symmetry of the limiting Hodge numbers](#periodkashiwararank) recovers freeness. The [disc theorem](#periodschmiddisc) combines the two directions.

<a name="periodkashiwaralimit"></a>

<details>
<summary>Opposition on the limit from the original weight grades · <code>PeriodKashiwaraLimit</code></summary>

[Lean source](../PeriodKashiwaraLimit.lean) · [Supporting files](../PeriodKashiwaraLimit/)

[The theorem](../PeriodKashiwaraLimit/Theorem.lean) concerns a nilpotent operator N, original weights W, relative monodromy weights M, and two decreasing flags. N lowers both flags by one. Opposition for M on each original weight grade is equivalent to opposition on every W step, and also to opposition on the whole space, each step and each subquotient together with strict compatibility of the three filtrations. The subquotients are represented by the inverse images of their subspaces. The original weight indices may be nonconsecutive. There is no assumption of a splitting.

The argument uses the injectivity and surjectivity bounds for relative monodromy as in [Kashiwara, §3.1](https://content.ems.press/assets/public/full-texts/serials/prims/22/5/3317/online/10.2977-prims-1195177264.pdf#page=9). [Strict](../PeriodKashiwaraLimit/Strict.lean) derives strictness on a single opposed grade. [Compatibility](../PeriodKashiwaraLimit/Compatibility.lean) gives an induction descending in monodromy degree. Below the center, it lifts the intersection through a higher degree by surjectivity. Above the center, it maps the obstruction to a lower degree and uses injectivity on the previous weights. [Opposition](../PeriodKashiwaraLimit/Opposition.lean) then proves opposition on the extension. [Quotient](../PeriodKashiwaraLimit/Quotient.lean) treats all intervals of original weights.

This is a linear algebra theorem. It leaves the existence of relative monodromy and the pure limit theorem for each original weight grade as separate questions.

</details>

<a name="periodkashiwarabetti"></a>

<details>
<summary>The rational mixed limit and strict morphisms · <code>PeriodKashiwaraBetti</code></summary>

[Lean source](../PeriodKashiwaraBetti.lean) · [Supporting files](../PeriodKashiwaraBetti/)

[The theorem](../PeriodKashiwaraBetti/Theorem.lean) uses the rational derived stalk and the integral lattice of a stable relative pair. Given original rational parallel weights and a bounded transverse candidate for the limiting Hodge flag, it proves the following equivalence. There is a unique mixed Hodge structure with that flag, relative monodromy weights, and all original weight subspaces as mixed substructures if and only if relative monodromy exists and the original grades are opposed for their monodromy weights.

[Reality](../PeriodKashiwaraBetti/Reality.lean) proves that the actual logarithm commutes with the lattice conjugation and that the candidate relative weights are rational. [Logarithm](../PeriodKashiwaraBetti/Logarithm.lean) proves that every power of the logarithm is a strict morphism into the corresponding Tate twist, simultaneously for Hodge and monodromy weights. [Maps](../PeriodKashiwaraBetti/Maps.lean) proves strictness for rational morphisms compatible with the original weights, the limiting Hodge flag and the logarithms.

</details>

<a name="periodkashiwaradisc"></a>

<details>
<summary>The mixed limit on an arbitrary meromorphic boundary disc · <code>PeriodKashiwaraDisc</code></summary>

[Lean source](../PeriodKashiwaraDisc.lean) · [Supporting files](../PeriodKashiwaraDisc/)

[The theorem](../PeriodKashiwaraDisc/Theorem.lean) takes an accepted graded-polarizable rational variation on the relative cohomology of a smooth stable stratum. It takes the Hodge flag at the origin of any unipotent Deligne extension and carries it to the Betti fiber by the perverse comparison. [Horizontal](../PeriodKashiwaraDisc/Horizontal.lean) derives the boundedness and transversality of that flag by the logarithmic residue formula.

[Criterion](../PeriodKashiwaraDisc/Criterion.lean) gives a necessary and sufficient test for existence of the unique mixed Hodge limit with the original weight steps as mixed substructures. They are existence of relative monodromy and opposition of the induced filtrations on every original weight grade. In particular, there is no independent mixed opposition hypothesis on the entire space. The remaining opposition test is on the original grades in the limiting filtration. The statement is conditional on an accepted variation and does not assert the pure limit theorem.

</details>

<a name="periodkashiwaranumbers"></a>

<details>
<summary>Symmetry of the limiting Hodge numbers · <code>PeriodKashiwaraNumbers</code></summary>

[Lean source](../PeriodKashiwaraNumbers.lean) · [Supporting files](../PeriodKashiwaraNumbers/)

[The theorem](../PeriodKashiwaraNumbers/Theorem.lean) assumes opposition on the monodromy grades of each original weight and the relative Lefschetz isomorphisms. It proves numerical symmetry on each original weight c. With a real structure the dimensions of the filtered subspaces at p and c + 1 − p add up to the dimension of that weight grade.

[Lefschetz](../PeriodKashiwaraNumbers/Lefschetz.lean) proves equality of the filtered ranks across opposite monodromy grades, with the Tate index shift. [Symmetry](../PeriodKashiwaraNumbers/Symmetry.lean) sums these equalities over intervals symmetric about the original center. [Conjugate](../PeriodKashiwaraNumbers/Conjugate.lean) identifies the dimensions for the two flags using the integral lattice.

The Hodge numbers are symmetric even when the limiting filtration on an entire original grade is mixed.

</details>

<a name="periodkashiwararank"></a>

<details>
<summary>The mixed limit implies boundary admissibility · <code>PeriodKashiwaraRank</code></summary>

[Lean source](../PeriodKashiwaraRank.lean) · [Supporting files](../PeriodKashiwaraRank/)

[The theorem](../PeriodKashiwaraRank/Theorem.lean) is local on any meromorphic disc in any smooth geometric stratum with an accepted variation. It identifies freeness of all double grades with symmetry of the limiting Hodge numbers on the original weight grades. Existence of a mixed Hodge limit with the relative monodromy weights and all original weight steps as mixed substructures **implies both** boundary conditions. Equivalently, the second boundary condition together with graded opposition implies the first, and there is a unique such limit.

[Nearby](../PeriodKashiwaraRank/Nearby.lean) derives the symmetry on the punctured disc from the graded polarizations. [Formal](../PeriodKashiwaraRank/Formal.lean) bounds each nearby intersection dimension by its special value. [Rigidity](../PeriodKashiwaraRank/Rigidity.lean) uses pairs of complementary indices in order of increasing weight. Symmetry at zero forces equality at every step. [Limit](../PeriodKashiwaraRank/Limit.lean) obtains that symmetry from the relative Lefschetz maps and graded opposition, using the integral conjugation in the actual Betti stalk.

This result does not infer graded opposition from mere quasi-unipotence or regular singularities. The [mixed reduction](#periodkashiwaralimit) identifies the necessary pure input.

</details>

<a name="periodschmiddisc"></a>

<details>
<summary>Saito's two tests and the actual limiting mixed Hodge structure · <code>PeriodSchmidDisc</code></summary>

[Lean source](../PeriodSchmidDisc.lean) · [Supporting files](../PeriodSchmidDisc/)

`SharpPeriods.SchmidDisc.verified` proves a criterion on any smooth geometric stratum carrying an accepted rational graded-polarizable system. On a meromorphic disc fix a unipotent power cover and the Betti identification. The two boundary conditions hold exactly when the rational nearby cohomology admits a mixed Hodge structure with the following properties, which determine it uniquely. Its Hodge filtration is the specialization in the unipotent Deligne extension, its weight filtration is relative monodromy and every original weight step is a substructure. Existence in one chart with the common integral cover exponent suffices. The conclusion holds in every chart after every unipotent power cover.

The converse to the necessity proof in KashiwaraRank works in all Hodge types. Local freeness gives holomorphic lifts in each intersection of the two extended filtrations. The error along a ray decreases faster than any inverse power of the height. SchmidGeometric and SchmidPure then prove opposition on the monodromy grades of each original weight quotient. The three-filtration theorem in KashiwaraLimit proves opposition and strict compatibility for the extension. The full rational conclusion, strictness of logarithm powers and functoriality are in KashiwaraBetti.

The comparison uses the [two disc conditions](https://arxiv.org/pdf/1605.00435#page=13), [Kashiwara’s limit theorem](https://content.ems.press/assets/public/full-texts/serials/prims/22/5/3317/online/10.2977-prims-1195177264.pdf#page=9) and the [one-variable estimates and rescaling argument of Sabbah and Schnell](https://www.math.stonybrook.edu/~cschnell/pdf/papers/VHS-disk.pdf). The theorem constructs the mixed limit from the two tests. It makes no assertion that arbitrary mixed extensions pass them.

</details>

## Primitive polarization and bounds for monodromy

Identify the [primitive subquotients](#periodkashiwaraprimitive) and follow the [polarization](#periodprimitivedisc) from an original weight grade to its primitive parts. Once both disc tests hold, the range of Hodge indices gives a [nilpotence bound on the whole stalk](#periodprimitivestructure).

<a name="periodkashiwaraprimitive"></a>

<details>
<summary>Primitive decomposition on a relative monodromy grade · <code>PeriodKashiwaraPrimitive</code></summary>

[Lean source](../PeriodKashiwaraPrimitive.lean) · [Supporting files](../PeriodKashiwaraPrimitive/)

`KashiwaraPrimitive.verified` works on the interval $B/A$ of original weights in a limiting mixed Hodge structure. The layer of degree $m$ is $B\cap M_m$ modulo its intersection with $A+M_{m-1}$. If the relative Lefschetz isomorphisms are centered at $c$, the primitive part in degree $c+j$ is the kernel of $N^{j+1}$ to degree $c-j-2$ on this interval.

The numerator and denominator are substructures. The primitive types span and are independent modulo the denominator. The layer decomposes into its primitive part and the image by the logarithm of the layer two degrees higher. This decomposition is strict for either Hodge flag. The last lemma proves nondegeneracy on the quotient from orthogonality of different types and definiteness on each type.

</details>

<a name="periodschmidprimitive"></a>

<details>
<summary>Primitive polarization of a limiting period map · <code>PeriodSchmidPrimitive</code></summary>

[Lean source](../PeriodSchmidPrimitive.lean) · [Supporting files](../PeriodSchmidPrimitive/)

`SchmidPrimitive.verified` strengthens the opposition theorem of `SchmidPure`. On the primitive part of each monodromy grade the form obtained by inserting $(iN)^k$ in the second argument of the initial Hermitian form is well defined. Distinct Hodge types are orthogonal. On each type of index $p$ its product with $(-1)^p$ is strictly positive away from the preceding weight step. The conventions here use the normalized Hodge indices and the period map generator for which the deck transformation is $\exp N$.

The proof works in the rescaled limit. Write $Z$ for the degree $-2$ part of $iN$. For primitive $x$ of degree $k$, the expansion of $\exp(2Z)x$ stops at degree $k$. This puts $\exp(Z)x$ in a single summand of the rescaled positive polarized structure. Sliding the exponential across its form, degree orthogonality leaves just the term with coefficient $2^k/k!$. The last step descends the resulting identities to arbitrary representatives of the original grade.

</details>

<a name="periodprimitivebetti"></a>

<details>
<summary>Primitive parts on the rational geometric stalk · <code>PeriodPrimitiveBetti</code></summary>

[Lean source](../PeriodPrimitiveBetti.lean) · [Supporting files](../PeriodPrimitiveBetti/)

`PrimitiveBetti.verified` applies the relative Lefschetz decomposition to the cohomology of an arbitrary pair with supplied graded-polarizable flags and a limiting structure. Both the primitive numerator and its denominator are scalar extensions of the subspaces computed on the rational stalk by the normalized logarithm and the two weights.

In cohomology transport conventions the Hermitian primitive form is the original grade's Hermitian form with $(-iN)^j$ inserted in the second slot. It takes rational values after removing the Weil phase on rational inputs. The original grading on the Betti side is retained. The lemma reduces polarizability to lower-weight vanishing, orthogonality of distinct primitive types and signed positivity on each type. These three assertions imply that both radicals on the primitive numerator are **exactly** the denominator.

</details>

<a name="periodprimitivehermitian"></a>

<details>
<summary>A polarized structure from a sesquilinear pairing · <code>PeriodPrimitiveHermitian</code></summary>

[Lean source](../PeriodPrimitiveHermitian.lean) · [Supporting files](../PeriodPrimitiveHermitian/)

The target `PrimitiveHermitian.verified` constructs the unique `HodgeStructure` with the given conjugation, types and form. Inputs are an involution fixing a spanning rational set, a finite spanning family of conjugate types, orthogonality, signed positivity and rational values after removal of the Weil phase.

Hermitian symmetry follows by polarization and orthogonality. The associated rational bilinear form has the symmetry prescribed by the weight. The theorem verifies the sign in the Hodge–Riemann relation for the bilinear form and the reconstruction of the original sesquilinear form.

</details>

<a name="periodprimitivequotient"></a>

<details>
<summary>Hodge structures on primitive rational subquotients · <code>PeriodPrimitiveQuotient</code></summary>

[Lean source](../PeriodPrimitiveQuotient.lean) · [Supporting files](../PeriodPrimitiveQuotient/)

`PrimitiveQuotient.verified` descends the specified primitive form to the quotient by the lower weights. It identifies the quotient conjugation, the full integral lattice obtained by restriction and projection and every Hodge step. The resulting `HodgeStructure` is unique with those types and values of the form. Its bilinear polarization has rational values and a common finite denominator on the induced integral lattice.

This theorem works for a pure rational subquotient of any mixed Hodge structure with the stated orthogonality and positivity relations. The quotient is a Lean vector-space quotient.

</details>

<a name="periodprimitivedisc"></a>

<details>
<summary>Polarized limits on the original relative cohomology · <code>PeriodPrimitiveDisc</code></summary>

[Lean source](../PeriodPrimitiveDisc.lean) · [Supporting files](../PeriodPrimitiveDisc/)

For an accepted system on a smooth geometric stratum, `PrimitiveDisc.verified` identifies the two disc conditions with a unique limit satisfying `SaitoInvariant.Full` and the primitive polarization theorem on **every** original weight and monodromy grade. The input polarization is that of the original system. There is no extra limit or primitive polarization hypothesis.

`PrimitiveDisc.scales` proves the exact change of convention. The period map generator on the cover represents $-eN$, where $e$ is the ramification degree and $N$ the unipotent logarithm of a positive turn acting on cohomology. The rescaled primitive pairing is $e^j$ times the geometric one. The positive factor cancels. Lean proves the Hodge–Riemann signs, orthogonality, rational comparison, primitive and Lefschetz decompositions, and nondegeneracy on the quotient. A nonzero type still has its first Hodge index in the original range of the variation.

</details>

<a name="periodprimitivestructure"></a>

<details>
<summary>Primitive Hodge structures and monodromy bounds · <code>PeriodPrimitiveStructure</code></summary>

[Lean source](../PeriodPrimitiveStructure.lean) · [Supporting files](../PeriodPrimitiveStructure/)

For an accepted variation on the relative cohomology of a pair, `verified` characterizes both boundary tests by a unique limit on each disc. `Full` includes the strict comparison on the original disc and the polarized primitive decomposition from [PrimitiveDisc](#periodprimitivedisc).

`Grade.construct` builds the pure Hodge structure on the primitive quotient for each original weight and every primitive degree $j$. The Betti lattice determines its real structure, the limiting Hodge flag determines its filtration, and the original polarization and monodromy determine its Hermitian form. The structure with these data is unique. The integral denominators are controlled on each quotient.

If a weight grade originally has Hodge indices in $[a,a+n]$, its degree $j$ primitive quotient has indices in $[a+j,a+n]$. It vanishes for $j\gt n$, and $N^{n+1}$ vanishes on the original grade. If all the Hodge indices lie in $[a,b]$, the limiting weights lie in $[2a,2b]$. `Whole` bounds the logarithm on the entire stalk and proves $(T^e-1)^{b-a+1}=0$ over both $\mathbb Q$ and $\mathbb C$ whenever $T^e$ is unipotent and $b\ge a$. It applies with any such exponent. The conclusion uses the two disc tests. It does not establish them for every pair.

</details>

## Weights on nearby and vanishing cycles

Compare the [gluing data on a unipotent cover](#periodsaitonearby) with the [filtered extensions on the original disc](#periodsaitocurve). On that disc only the generalized eigenspace for eigenvalue one contributes to the [exceptional gluing](#periodsaitoinvariant).

<a name="periodkashiwaraglue"></a>

<details>
<summary>Canonical vanishing-cycle weights · <code>PeriodKashiwaraGlue</code></summary>

[Lean source](../PeriodKashiwaraGlue.lean) · [Supporting files](../PeriodKashiwaraGlue/)

For two arrows f and g with composite N on the nearby space, `SharpPeriods.KashiwaraGlue.verified` constructs the unique weights on the vanishing space that have strict support on every grade and the prescribed relative filtration P. The inputs are the original weights W on the punctured curve, the relative filtration M for N, and the two shift conditions f(Mⱼ) ⊆ Pⱼ and g(Pⱼ) ⊆ Mⱼ₋₂. The nearby module uses W shifted up by one. The vanishing module has step

$$f(W_{k-1}) + P_k \cap g^{-1}W_{k-2}.$$

The formula is natural over arbitrary commutative rings. The relative filtration of the composite fg is P. The proof gives the direct decomposition into the image and punctual kernel on the original weight grades.

For the open direct image take f = N, g = id and P = M shifted up by two. This recovers [Kashiwara’s star operation, §3.4](https://content.ems.press/assets/public/full-texts/serials/prims/22/5/3317/online/10.2977-prims-1195177264.pdf#page=14). The extension by zero uses f = id, g = N and P = M. Restricting the direct-image filtration to im N gives the intermediate weights. The map from shriek to star is strict whenever N is strict into the shifted relative filtration. These are statements on the gluing spaces.

</details>

<a name="periodkashiwaraweights"></a>

<details>
<summary>Weight and Hodge filtrations at a puncture · <code>PeriodKashiwaraWeights</code></summary>

[Lean source](../PeriodKashiwaraWeights.lean) · [Supporting files](../PeriodKashiwaraWeights/)

`KashiwaraWeights.verified` connects a weight flag in finitely many strictly increasing integral weights to its integer indexing, including gaps. It gives the canonical filtration of `KashiwaraGlue` for a mixed Hodge structure on nearby cycles and one on vanishing cycles when the canonical map has type (0,0) and variation has type (−1,−1).

Every vanishing weight step is a substructure for the monodromy and Hodge filtrations. Every weight interval inherits opposition. The defining sum formula holds after intersecting with an arbitrary relative monodromy step and either Hodge flag. For the two open extensions the map from extension by zero to the direct image is strict on all three filtrations simultaneously. Its image has the induced filtrations of the intermediate extension.

</details>

<a name="periodsaitonearby"></a>

<details>
<summary>Canonical extension weights on a unipotent cover · <code>PeriodSaitoNearby</code></summary>

[Lean source](../PeriodSaitoNearby.lean) · [Supporting files](../PeriodSaitoNearby/)

`SaitoNearby.verified` uses the actual relative cohomology, transport and logarithmic lattice of a regular realization. For a supplied accepted variation the two boundary tests on a represented disc are equivalent to existence of a unique mixed limit with the following gluing results.

* For the normalized logarithm of unipotent monodromy on the rational stalk, `KashiwaraGlue` determines weights of the extension by zero, the open direct image and their common intermediate extension.
* All three flags on the complex side agree with scalar extension from the rational stalk and contract to the original rational flags. The map onto the intermediate weights is strict over both fields.
* The complex result includes the strict simultaneous Hodge and monodromy lifts of `KashiwaraWeights`.

Here the full nearby space gives the unipotent data **after** the finite cover. On the original disc only the eigenvalue one contributes to the exceptional gluing. The results use the input variation and do not construct a mixed direct image for an arbitrary pair.

</details>

<a name="periodsaitodifferential"></a>

<details>
<summary>Differential submodules of a meromorphic connection · <code>PeriodSaitoDifferential</code></summary>

[Lean source](../PeriodSaitoDifferential.lean) · [Supporting files](../PeriodSaitoDifferential/)

Fix a rationally specializable connection on the germ of a smooth curve and a horizontal subspace $W$ of the localized system. $U$ is a module over holomorphic germs inside the localization. The target `SaitoDifferential.verified` classifies all $U$ closed under ordinary differentiation with localization $W$.

The possibilities correspond exactly to subspaces of the exceptional grade between $\partial\operatorname{Gr}_V^1 W$ and $\operatorname{Gr}_V^0 W$. The inverse takes the preimage in $V^0$, intersects with $W$ and generates by differentiation. The proof also identifies the effect of intersecting with the intermediate extension. It works for horizontal subspaces of arbitrary rank.

On both filtered extensions of `BoundaryFiltered`, C1 is equivalent to exact compatibility of the Hodge, V and extended weight filtrations for any choice of such differential extensions of the horizontal steps. In particular it applies when the weights on the actual vanishing cycles differ from the original horizontal weights. The joint lifting statement includes negative V-indices.

</details>

<a name="periodsaitovanishing"></a>

<details>
<summary>Weight filtration of a meromorphic differential module · <code>PeriodSaitoVanishing</code></summary>

[Lean source](../PeriodSaitoVanishing.lean) · [Supporting files](../PeriodSaitoVanishing/)

The target `SaitoVanishing.verified` uses a rationally specializable connection, bounded horizontal weights and a relative monodromy filtration on the unipotent nearby grade. It constructs bounded increasing weights in the actual localization and on its intermediate extension.

* The arrows are normal differentiation and multiplication by the normal coordinate. Their two composites are exactly the normalized nilpotent operators on grades one and zero.
* At weight $k$, the localization is the given weight $k-1$ of the variation. On grade zero the weights are uniquely forced by the direct-sum condition for strict support on the weight grades and by relative monodromy. The variation map sends this filtration to Kashiwara's shifted star filtration on grade one.
* Generating a differential submodule from the preimage of the exceptional step gives the unique filtration with these properties. Restricting it to the intermediate extension gives the unique filtration with the corresponding strict support decomposition on the image of the canonical map.
* The Hodge freeness test is equivalent to exact compatibility of these shifted weights with Hodge and V. The proof gives simultaneous lifts to their intersections.

The dimension shift here is for a smooth curve. This is a local differential-module theorem.

</details>

<a name="periodsaitocurve"></a>

<details>
<summary>Admissibility and canonical extension weights on the original disc · <code>PeriodSaitoCurve</code></summary>

[Lean source](../PeriodSaitoCurve.lean) · [Supporting files](../PeriodSaitoCurve/)

`SaitoCurve.verified` applies to any accepted graded-polarizable mixed system for a regular realization of a geometric pair on a smooth stratum.

* `star` and `middle` are explicit filtrations of differential modules on the **original** curve germ. They use the nearby filtration computed from the residue at index one and the horizontal weights. The ambient Hodge filtrations are the uniquely generated ones of `BoundaryFiltered`.
* `Open` and `Image` are intrinsic tests on a candidate filtration. They use localization with the curve dimension shift, compatibility of Hodge, weight and V, existence of relative monodromy on every nearby V-grade with index in $(0,1]$, and strict support on weight grades together with relative monodromy on the exceptional vanishing space.
* On a given disc each intrinsic test has a unique solution exactly when [conditions (3.1.5) and (3.1.6)](https://arxiv.org/pdf/1605.00435#page=13) hold. Lean gives the solution, the relative weights at **every** positive index and simultaneous lifts to Hodge and weight steps on all V-grades. Equivalently, after fixing a unipotent power cover and the identification with nearby Betti cohomology, there is a unique rational limiting mixed Hodge structure with the gluing properties of `SaitoNearby`.
* Requiring the local construction only on algebraic arcs in affine charts is equivalent to the tests on all meromorphic discs.

This constructs the local filtered differential extensions from an admissible variation. The general construction from an arbitrary algebraic pair remains to be formalized. See [Saito, A young person's guide to mixed Hodge modules, §3 and Appendices B–C](https://arxiv.org/pdf/1605.00435).

</details>

<a name="periodsaitoinvariant"></a>

<details>
<summary>Rational comparison of filtered extensions on the original disc · <code>PeriodSaitoInvariant</code></summary>

[Lean source](../PeriodSaitoInvariant.lean) · [Supporting files](../PeriodSaitoInvariant/)

The closed target `SaitoInvariant.verified` identifies the exceptional grade of `SaitoCurve` with rational gluing data for the actual loop of the pair, for arbitrary quasi-unipotent monodromy.

The projection to the generalized eigenspace for eigenvalue one is rational. It preserves the limiting Hodge filtration by decomposition into the characters of a finite cover. It is a morphism of the limiting mixed Hodge structure and preserves the extended weights. Restricting the three open weight filtrations to this subspace commutes with extension of scalars from the rational cohomology stalk.

For the open and intermediate differential extensions the specialization at grade zero of the intersection of each Hodge and shifted weight step equals the simultaneous intersection on that eigenspace under the variation map. For the intermediate extension the latter is further intersected with the image of the logarithm. The Hodge filtration on the entire intermediate differential module equals the restriction from the localization. This proves strictness of the inclusion, including the exceptional grade and sections of all pole orders.

`Full` collects these conclusions for an accepted variation. The theorem shows that the two tests on any meromorphic disc are equivalent to existence of a unique mixed limit satisfying `Full` in every represented unipotent reduction. The comparison uses rational nearby cohomology and the differential module on the original disc. It does not identify a global mixed Hodge module on a singular base.

</details>

## Substructures and exactness of limits

First use [filtration degrees](#periodfiltrationdegree) to detect mixed substructures. The [monodromy degree inequality](#periodmonodromydegree) explains when the relative filtration restricts to a subspace. For a compatible rational map between two limits, [strictness](#periodsaitoexact) holds on intersections of the original weights, monodromy weights and Hodge steps.

<a name="periodfiltrationdegree"></a>

<details>
<summary>Detecting mixed Hodge substructures by degrees · <code>PeriodFiltrationDegree</code></summary>

[Lean source](../PeriodFiltrationDegree.lean) · [Supporting files](../PeriodFiltrationDegree/)

The degree of an increasing filtration on a subspace is the sum of its indices times the dimensions of its grades. For a decreasing filtration the increasing flag here uses the negative of the Hodge index.

`verified` proves that the sum of the weight degree and both Hodge degrees is nonnegative on every subspace of a finite complex mixed Hodge structure. It is zero exactly for mixed Hodge substructures. On a rational subspace the two Hodge degrees agree. The proof sums inequalities on all complementary Hodge ranks of each weight quotient and recovers opposition from equality. This gives a test using only the three individual dimension profiles.

The proofs of summation by parts and strict degree comparison work with bounded sequences on the integers. `Columns` compares the first moments of a finite array when positive grades inject into negative ones.

</details>

<a name="periodmonodromydegree"></a>

<details>
<summary>Restricting the relative monodromy filtration · <code>PeriodMonodromyDegree</code></summary>

[Lean source](../PeriodMonodromyDegree.lean) · [Supporting files](../PeriodMonodromyDegree/)

Let $N$ be a nilpotent operator, $W$ the original weights and $M$ a relative monodromy filtration. For an $N$-stable subspace $A$, `verified.degree` proves that the degree of $M$ on $A$ is at most that of $W$. Positive monodromy grades inject into opposite grades when $W$ is imposed after intersecting with the monodromy grade. The proof compares this order of operations with imposing $W$ before taking the grade.

Equality forces the two orders to agree, including surjectivity onto the low grades in $A$. Thus $W$ and $M$ are compatible with $A$. The restrictions and the images in the quotient are relative monodromy filtrations there. These conclusions need no splitting of $A$ in the original representation.

`verified.limit` combines this inequality with [FiltrationDegree](#periodfiltrationdegree). For a rational $A$, lower bounds for the limiting Hodge ranks with the expected degree force equality at every index, a mixed Hodge substructure and exact relative monodromy. This separates the linear algebra from the problem of obtaining the bounds by specialization.

</details>

<a name="periodsaitoexact"></a>

<details>
<summary>Exactness of the mixed limit · <code>PeriodSaitoExact</code></summary>

[Lean source](../PeriodSaitoExact.lean) · [Supporting files](../PeriodSaitoExact/)

`Data` consists of a lattice, a nilpotent candidate, original weights and a specialized Hodge flag. The total Hodge degree agrees with the original weight degree. `Limit` asks for the mixed Hodge structure with that Hodge flag and the relative monodromy weights, in which every original weight step is a substructure.

For a rational morphism respecting the three inputs, `verified` proves the following statements.

- When both limits exist, the morphism is strict on simultaneous intersections of the original weights, monodromy weights, and either Hodge flag. Its kernel and image satisfy the subobject criterion of [MonodromyDegree](#periodmonodromydegree).
- For an injection, a limit on the target gives a unique limit on the source, with all three filtrations pulled back.
- For a surjection, a limit on the source gives a unique limit on the target, with all three filtrations projected.

The hypotheses require preservation of the original weights and specialized Hodge flags. Strictness and the resulting equalities of ranks are conclusions. The rational lattices of the two spaces need not be integrally isomorphic.

</details>

<a name="periodsaitodegree"></a>

<details>
<summary>The Hodge degree before imposing admissibility · <code>PeriodSaitoDegree</code></summary>

[Lean source](../PeriodSaitoDegree.lean) · [Supporting files](../PeriodSaitoDegree/)

`data` reads the original integral-indexed weights, the normalized Betti logarithm and the limiting Hodge flag in an actual unipotent Deligne chart. The variation on the smooth stratum must be accepted.

The Hodge filtration has the same dimensions before and after specialization, simultaneously in all indices. The untwisted weight flag is constant. Symmetry of the polarized nearby grades therefore determines the degree of the limiting Hodge flag even if some double-graded ranks jump. `central_degree` and `stalk_degree` use neither boundary test.

`verified` identifies the existence statement of [SaitoExact](#periodsaitoexact) for these data with the two boundary tests on the given disc. This uses the pure limiting theorem of [SchmidDisc](#periodschmiddisc).

</details>

<a name="periodsaitosubvariation"></a>

<details>
<summary>Admissibility of subvariations and quotients · <code>PeriodSaitoSubvariation</code></summary>

[Lean source](../PeriodSaitoSubvariation.lean) · [Supporting files](../PeriodSaitoSubvariation/)

`verified` applies to two geometric relative cohomology systems on the same smooth stratum. Supply accepted graded-polarized variations on each and a flat rational morphism respecting the increasing original weights and decreasing Hodge filtrations on the stratum. The finite presentations of the weight flags, the cohomological degrees and the regular perverse realizations may all differ. The morphism may be specified on cohomology or contravariantly on cycles.

- Along an injection, both boundary tests pass from the target to the source.
- Along a surjection, both tests pass from the source to the target.
- When both sides are admissible, every such morphism is strict for the simultaneous intersections of the limiting Hodge, relative monodromy and original weight filtrations. Its kernel and image inherit the mixed limit.

The theorem applies to each individual meromorphic disc and to the condition on all such discs. Neither boundary test on the new variation is an input to the transfer. The proof puts both variations in a common Deligne chart and applies [SaitoExact](#periodsaitoexact) with the unconditional total degree identity of [SaitoDegree](#periodsaitodegree). It requires the variations and morphism on the smooth stratum. It does not produce them for all pairs.

</details>

<a name="periodsaitocollections"></a>

<details>
<summary>Limits of mixed Hodge structures under several comparisons · <code>PeriodSaitoCollections</code></summary>

[Lean source](../PeriodSaitoCollections.lean) · [Supporting files](../PeriodSaitoCollections/)

`SharpPeriods.SaitoCollections.verified : Claims` takes a finite family of limiting mixed structures and a candidate with the ordinary Hodge number balance. The normalized logarithm must commute with the comparison maps. Each map is rational and preserves the original W and limiting F. Either jointly separating maps to the family or jointly generating maps from it suffice.

The theorem constructs the unique limit on the candidate. It gives all three filtrations (original W, relative monodromy weights and limiting F) as intersections of inverse images or sums of images. Every comparison is strict for the three filtrations. The proof uses additivity of filtration degree and the relative monodromy identities on the product.

</details>

## Detecting admissibility on ordinary fibers

For an existing variation, [pointwise rational comparisons](#periodsaitodetection) can transfer admissibility even if the maps vary from point to point. The [joint test](#periodsaitojoint) needs comparisons only on a dense open. The [Lean examples](#periodsaitoresults) show how to extract curve and boundary statements.

<a name="periodhodgeincidence"></a>

<details>
<summary>Rational Hodge morphisms over a one-dimensional domain · <code>PeriodHodgeIncidence</code></summary>

[Lean source](../PeriodHodgeIncidence.lean) · [Supporting files](../PeriodHodgeIncidence/)

[Theorem](../PeriodHodgeIncidence/Theorem.lean) applies to subspaces of two fixed complex vector spaces, generated by holomorphic sections of constant rank over a connected domain in the complex plane. For a fixed linear map, respecting the subspaces at an uncountable set of points implies respecting them everywhere. The proof exhibits a holomorphic minor at any point of failure.

Given full lattices and two filtrations by such spaces, [Avoid](../PeriodHodgeIncidence/Avoid.lean) removes one countable set of points after which **every** rational filtration morphism at **any** remaining point respects the filtrations throughout the domain. No continuous choice of maps is required.

</details>

<a name="periodmonodromyhom"></a>

<details>
<summary>Rigidity of mixed morphisms under unipotent monodromy · <code>PeriodMonodromyHom</code></summary>

[Lean source](../PeriodMonodromyHom.lean) · [Supporting files](../PeriodMonodromyHom/)

[Theorem](../PeriodMonodromyHom/Theorem.lean) treats a class of rational mixed Hodge morphisms closed under the difference of simultaneous conjugation and identity. Suppose both operators are unipotent. On each weight grade an invariant Hodge subspace must admit an invariant complement. [Polarized](../PeriodMonodromyHom/Polarized.lean) constructs it by orthogonality whenever the operator preserves the polarization and the subspace respects the Hodge decomposition.

[Unipotent](../PeriodMonodromyHom/Unipotent.lean) makes the difference operator on Hom nilpotent. A final nonzero difference would be equivariant. On each grade, an equivariant partial inverse could then be constructed by splitting its kernel and image. The [trace](../PeriodMonodromyHom/Trace.lean) of the composite would be its rank and would also vanish by conjugation invariance. The difference must therefore lower weight, so strictness makes it zero. The argument uses no splitting of the mixed structures.

</details>

<a name="periodsaitodetection"></a>

<details>
<summary>Comparing fibers to detect admissibility · <code>PeriodSaitoDetection</code></summary>

[Lean source](../PeriodSaitoDetection.lean) · [Supporting files](../PeriodSaitoDetection/)

`SharpPeriods.SaitoDetection.verified : Claims` considers two accepted graded-polarized variations on regular realizations of two stable pairs over the same smooth base. The ranks, weights, cohomological degrees and shifts can differ. If each ordinary mixed fiber of the first admits a rational injection into the second and the second passes both boundary tests, the first passes both tests. The dual statement holds for rational surjections. The comparison preserves the integer-indexed W and F. It can be chosen separately at every point.

On each punctured disc, take two horizontal frames and a common unipotent cover. Outside a countable subset of the upper half-plane **every** rational map of mixed fibers preserves the filtrations under flat continuation. Analytic minors and countability give this fact. The space of such maps is stable under simultaneous deck transformation. Orthogonal Hodge projectors on the pure grades preserve each mixed subobject. Graded polarization and unipotence force the comparisons to commute with the deck transformation on the cover, hence with both normalized residues. The limit comparison in [`PeriodSaitoExact`](#periodsaitoexact) now applies.

This does not construct a global flat comparison on the base. Both ordinary variations are assumed. The larger one supplies boundary admissibility.

</details>

<a name="periodsaitojoint"></a>

<details>
<summary>From joint fiberwise tests to admissibility on the whole stratum · <code>PeriodSaitoJoint</code></summary>

[Lean source](../PeriodSaitoJoint.lean) · [Supporting files](../PeriodSaitoJoint/)

`SharpPeriods.SaitoJoint.verified : Claims` takes any finite family of accepted admissible systems on stable scheme pairs over the same smooth base and an accepted candidate. The weight centers, cohomological degrees, ranks and shifts need not agree. On a Zariski dense open, require that at each complex point there be either

* rational mixed maps from the candidate to the family with **zero common kernel**, or
* rational mixed maps from the family to the candidate with **images spanning the whole fiber**.

Both boundary conditions follow on the entire base, including for discs contained in the exceptional algebraic locus. Even the direction of the test may vary from point to point. On a single test disc it suffices to have comparisons at uncountably many parameters in common solution charts. The proof uses one unipotent cover, a common reference point outside a countable exceptional set, the limit theorem for finite products, and perturbation of arcs to enter the dense open.

There is also a version for intrinsic mixed structures realized in different intervals. In both versions the candidate's ordinary algebraic variation and graded polarization are inputs.

</details>

<a name="periodsaitoresults"></a>

<details>
<summary>Mixed comparison and boundary results · <code>PeriodSaitoResults</code></summary>

[Lean source](../PeriodSaitoResults.lean) · [Supporting files](../PeriodSaitoResults/)

[The assembly](../PeriodSaitoResults.lean) states the closed proposition for
each group below. The [formalization guide](../../../../docs/SharpPeriods.md)
describes the scope and the remaining general comparison problem.

- [Mixed structures](../PeriodSaitoResults/MixedStructures.lean) and [comparison maps](../PeriodSaitoResults/ComparisonMaps.lean)
- [Curve geometry](../PeriodSaitoResults/CurveGeometry.lean), [projective geometry](../PeriodSaitoResults/ProjectiveGeometry.lean) and [pure Hodge structures](../PeriodSaitoResults/PureHodge.lean)
- [Open curves](../PeriodSaitoResults/OpenCurves.lean), [marked geometry](../PeriodSaitoResults/MarkedGeometry.lean) and [curve variations](../PeriodSaitoResults/CurveVariations.lean)
- [Tests on discs](../PeriodSaitoResults/DiscTests.lean), [limits](../PeriodSaitoResults/Limits.lean) and [algebraic families](../PeriodSaitoResults/AlgebraicBoundary.lean)
- [Mixed comparison, including the degree-one existence criterion for arbitrary pairs](../PeriodSaitoResults/MixedComparison.lean)

`SharpPeriods.SaitoResults.verified` assembles the theorems listed in these
files. Conclusions about arbitrary pairs in arbitrary degree are
conditional on the comparison data specified by each theorem.

</details>

<a name="periodsaitoresults-extracting-the-curve-theorems-in-lean"></a>

<details>
<summary>Extracting the curve theorems in Lean · <code>PeriodSaitoResults</code></summary>

[Lean source](../PeriodSaitoResults.lean) · [Supporting files](../PeriodSaitoResults/)

The first statement concerns a single pair. `Small X` says that
the Krull dimension is at most one. `CompactSpace X.left`
refers to compactness in the Zariski topology, so it imposes
no compactness assumption on the complex points.

The second expands the conclusion for an isotrivial ambient
family. The chosen partition works for every degree. On each
piece, `Geometric` identifies the flags with those on the
original fibers. `BoundaryMixed.Both` is a conclusion for
every regular realization. Neither the flags nor admissibility
enter as hypotheses.

```lean
import PeriodDeligneGeometricCurves

open SharpPeriods AlgebraicGeometry CategoryTheory
open scoped SharpPeriods.Schemes

example (X Y : Schemes.Space) [LocallyOfFiniteType X.hom]
    [CompactSpace X.left] [IsSeparated X.hom]
    (s : DeligneCurveDimension.Small X) (i : Y ⟶ X) [IsClosedImmersion i.left] :
    ∀ k : ℕ, ∃! Z, DeligneCurves.Canonical s i k Z :=
  DeligneCurves.verified.intrinsic X Y s i

open DeligneGeometricCurves GeometricStrata RelativeBetti.Geometric

example {S X Y : Schemes.Space}
    [LocallyOfFiniteType S.hom] [CompactSpace S.left]
    [LocallyOfFiniteType X.hom] [CompactSpace X.left]
    (p : X ⟶ S) (i : Y ⟶ X) [IsClosedImmersion i.left] [IsSeparated p.left]
    (h : DeligneIsotrivialPairs.Isotrivial p) :
    ∃ (_ : DeligneCurveLocalization.SmallFibers p) (D : Partition S Set.univ),
      ∀ T ∈ D.pieces, ∃ u : Supports p i T.support, ∀ k : ℕ,
        ∃ Z : System p i T.enter u k, Geometric p i T.enter u k Z ∧
          ∀ v (A : PerversePeriods.Realization (P p i T.enter u k) v),
            MixedFlags.Accepted Z A ∧ BoundaryMixed.Both Z A :=
  DeligneGeometricCurves.verified.systems p i h
```

</details>

<a name="periodsaitoresults-extracting-two-criteria-in-lean"></a>

<details>
<summary>Extracting two criteria in Lean · <code>PeriodSaitoResults</code></summary>

[Lean source](../PeriodSaitoResults.lean) · [Supporting files](../PeriodSaitoResults/)

In a separate Lean file, the first example gives the rank equality needed for a unique
structure compatible with all curve maps. The second reduces
the two boundary conditions on an accepted system to the
weight test on the intermediate extension.

```lean
import PeriodCurvePullbacks
import PeriodSaitoCurve

open SharpPeriods AlgebraicGeometry

example (A : CurveComparisons.Site) :
    (∃! Z, CurveComparisons.Agrees (CurveComparisons.curve 1) A Z) ↔
      CurvePullbacks.defect A = 0 :=
  (CurvePullbacks.verified.numerical A).2

example {S : Schemes.Space} [Smooth S.hom] {P : GeometricPeriods.Pair S}
    {l : ℕ} {k : ℕ → ℤ} {d : ℤ} (T : MixedFlags.System P l k)
    (D : PerversePeriods.Realization P d) (h : MixedFlags.Accepted T D) :
    BoundaryMixed.Both T D ↔ SaitoCurve.ImageTest T D h :=
  (SaitoCurve.verified.weights T D h).2.2
```

</details>
