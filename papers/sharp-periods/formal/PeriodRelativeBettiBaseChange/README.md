# Base change for the relative Betti direct image

Let $p:X\to S$ be a morphism of complex schemes and $i:Y\hookrightarrow X$ a closed immersion. The question is whether the periods on a smooth piece of $S$ describe the restriction of the **original** relative direct image. [Theorem.lean](Theorem.lean) proves `SharpPeriods.RelativeBetti.BaseChange.verified : Claims`. Proper maps give an affirmative answer on every piece of a suitable finite stratification. Arbitrary maps give an affirmative answer over a common dense open. A punctured line shows why the distinction matters.

## Which objects and maps are compared?

Write

$$
B_K(p,i)= R p_*\operatorname{Cone}(K_X\to i_*K_Y)[-1]
$$

on the spaces of complex points in their ordinary topology. For a scheme morphism $u:T\to S$, let $p_T,i_T$ be the maps of the scheme-theoretic pullback pair. [Derived.lean](Derived.lean) and [Scalar.lean](Scalar.lean) construct the comparison

$$
u^{-1}B_K(p,i)\longrightarrow B_K(p_T,i_T)
$$

in the bounded below derived category for $K=\mathbb Q,\mathbb C$. [Full.lean](Full.lean) identifies the inverse image here with Mathlib's `mapDerivedCategory` on the original objects in the full derived category. When the comparisons are invertible, the full-category isomorphisms are `baseQ` and `baseC`.

The construction uses pullback of relative singular cochains, the [resolutions of the rational and complex cones](../PeriodRelativeBettiRational/README.md), and scalar extension. `cohomology` and `cohomologyC` identify the maps on each cohomology sheaf. `specialization` proves that the rational stalk map commutes with restriction to the actual fibers and with their canonical identification. The comparison uses these resolutions throughout. A separate identification with an abstract exchange transformation for arbitrary derived coefficients lies outside this result.

## When does base change hold?

The standing hypotheses are that $X,T$ have finite type over $\mathbb C$, and $S$ has locally finite type. No smoothness or reducedness of the pair is required.

* `proper_both` applies whenever $p$ is proper as a scheme morphism. The schemes $S,T$ need not be separated. `scheme_good` identifies the original rational stalk with the singular cohomology of the fiber pair. The analytic variant `analytic_computes` assumes a proper map on complex points and Hausdorff spaces of complex points for $X,T$.
* `open_both` applies to every $u$ inducing an open embedding on complex points, including every open immersion. This alone makes no assertion that the original stalk agrees with the cohomology of the fiber.
* `generic_both` gives a common dense Zariski open for any finite collection of pairs. It works simultaneously for every finite-type base change whose complex points land there.
* [Obstruction.lean](Obstruction.lean) proves an exact test. The two derived arrows are invertible under the same condition `Computes`. When the pulled-back pair is [stable](../PeriodRelativeBettiLocal/README.md), `stable_iff` identifies this condition with invertibility in every degree of specialization from the original rational stalk to the original fiber at every image point.

The proper case uses the scheme valuative criterion. [Proper.lean](Proper.lean) proves that universal closedness gives a proper map of complex point spaces, using the valuation ring of finite elements of an ultrapower of $\mathbb C$. Over affine charts of the base, separatedness gives Hausdorff total space. A simultaneous triangulation produces [neighborhood homotopies](Relative.lean) preserving the marking and the fiber. Closedness makes inverse images of base neighborhoods cofinal among neighborhoods of that fiber. [Close.lean](Close.lean) uses the homotopies to compute specialization.

## What follows for periods?

Assume also that $S$ has finite type. For any finite family of proper pairs, [`OriginalLES.common`](Consecutive.lean) gives one finite partition of the entire Zariski space into smooth affine immersed strata with the frontier condition. One bound works for all ordinary cohomological degrees of the original relative, ambient and marked direct images over both fields. On each stratum of complex dimension $d$, degree $k+d$ of perverse cohomology of the pulled-back original image is the Betti local system in degree $k$ shifted by $d$. [`OriginalLES.uniform`](Uniform.lean) gives the corresponding result over one dense Zariski open for arbitrary pairs. Its cohomological bound applies after base change into that open. Every smooth finite-type base change there has the comparison for all three terms. Use `LongExact.triple p i` to form the three terms from a pair.

[`OriginalLES.compatible`](Connecting.lean) intertwines all original long exact sequence arrows, including the connecting maps. [`OriginalLES.determines`](Consecutive.lean) identifies the unique differential-module map comparing each shifted arrow after extension of scalars. They form the [sequence exact on all algebraic stalks and affine sections](../PeriodRelativeBettiExact/README.md).

On smooth bases with base change and stability, [`Regular.canonical`](Realization.lean) realizes the complexified rational perverse layer by the shifted analytic de Rham complex of a regular algebraic left differential module. `unpack` takes any such comparison as input and `recovers` proves that the resulting derived comparison agrees with the input. `unique` gives the unique differential-module isomorphism respecting the prescribed comparisons. [Evaluation.lean](Evaluation.lean) and [Lattice.lean](Lattice.lean) identify the original stalk, its scalar extension, integral cohomology modulo torsion, evaluation on original cycles and transport along image paths. [`Regular.graphs`](Periods.lean) puts algebraic readings with single-valued scalar continuation along these paths in the [constructed period language](../PeriodRelativeBettiRealization/README.md).

## Limits of the comparison

The order of operations is inverse image of the original direct image, then perverse cohomology in the [single-stratum t-structure](../PeriodRelativeBettiPerverse/README.md). There is no claim that restriction commutes with a global perverse cohomology functor across strata. The regular comparison concerns the underlying differential module and Betti structure. It does not construct mixed Hodge module filtrations or their gluing across the boundary.

For $\mathbb A^1\setminus\{0\}\hookrightarrow\mathbb A^1$ with empty marking, the constant class persists on every neighborhood of zero, while the fiber is empty. [`Example.not_full`](Counterexample.lean) and [`Example.not_fullC`](Obstruction.lean) show that the two derived objects at zero admit no isomorphism over either field. Consequently one cannot replace the cone for a restricted nonproper pair by the inverse image of the original cone on arbitrary lower-dimensional strata without checking base change.
