# Specialization and boundary tests

[Guides by topic](../README.md#guides-by-topic) · [Module index](modules.md) · [Proof of Theorem 1.1](../../../../docs/SharpPeriods.md)

For a flat algebraic connection on a smooth base, start with [graph specialization](#periodspecializationsheaf) to construct the rational Kashiwara–Malgrange filtration along a regular function. For a variation with given Hodge and weight filtrations, start with [Saito’s two disc tests](#periodboundarymixed) to decide admissibility. The existence of the graph filtration alone does not settle either test.

For [affine families of curves](#periodboundarycurvelimits), both tests hold after stratification if every component meeting the unmarked locus is a point or a rational curve. Its proof runs from moving punctured lines through descent and stratification to the limiting mixed structure.

## Topics

Expand a module for selected results, hypotheses and source links. **Full note** links to the unabridged discussion. The Lean source specifies the complete hypotheses.

- [Arithmetic criteria for differential equations](#arithmetic-criteria-for-differential-equations)
- [Rational exponents and the canonical filtration](#rational-exponents-and-the-canonical-filtration)
- [Graph filtrations on a smooth base](#graph-filtrations-on-a-smooth-base)
- [Restriction and nearby cycles on a hypersurface](#restriction-and-nearby-cycles-on-a-hypersurface)
- [Regular singularities on strata and at infinity](#regular-singularities-on-strata-and-at-infinity)
- [Logarithmic lattices and Betti transport](#logarithmic-lattices-and-betti-transport)
- [Freeness and relative monodromy](#freeness-and-relative-monodromy)
- [Disc specialization and duality](#disc-specialization-and-duality)
- [Algebraic arcs and normal crossings](#algebraic-arcs-and-normal-crossings)
- [Pullback and descent of a variation](#pullback-and-descent-of-a-variation)
- [Quotients and Hodge–Tate systems](#quotients-and-hodgetate-systems)
- [Pinching moving punctured lines](#pinching-moving-punctured-lines)
- [Intrinsic Hodge and weight filtrations on curves](#intrinsic-hodge-and-weight-filtrations-on-curves)
- [Spreading a normalization over the base](#spreading-a-normalization-over-the-base)
- [Marked components and isolated points](#marked-components-and-isolated-points)
- [Stratified families and their limits](#stratified-families-and-their-limits)

## Arithmetic criteria for differential equations

For a flat rational system, see how nilpotence of the $p$-curvature yields [rational exponents](#periodkatz). For a Weyl module, follow the [relations modulo primes](#periodspecializationcenter) through localization and coordinate integration to [relative de Rham cohomology](#periodspecializationimage).

<a name="periodnil"></a>

<details>
<summary>Arithmetic nilpotence of the period equations · <code>PeriodNil</code></summary>

[Lean source](../PeriodNil.lean) · [Supporting files](../PeriodNil/)

`SharpPeriods.Nil.verified` collects two consequences of the polynomial
`GKZ.Laws D s`. In `PeriodNil.GKZ`, `of_gkz` gives a
`Horizontal.Principal.NilModel` of the complexified real system.
`uniform_of_gkz` proves more. There is one finitely generated differential
subring of the rational function field containing every coordinate and
matrix entry. Each coordinate has one exponent `k` such that for every
odd prime `p`, the iterated covariant derivative of order `p*k` on
every standard row belongs entrywise to `p` times the subring.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodnil)

</details>

<a name="periodmixed"></a>

<details>
<summary>Period branches of mixed geometric origin · <code>PeriodMixed</code></summary>

[Lean source](../PeriodMixed.lean) · [Supporting files](../PeriodMixed/)

`SharpPeriods.Mixed.verified` proves arithmetic nilpotence
in every frame of a differential module built from projective
connecting maps and constant modules. The ground field is a
finite extension of $\mathbb C(t_1,\ldots,t_n)$ with derivations
extending the coordinate derivatives. The supporting ring
can depend on the frame. On a finite atlas of semialgebraic
patches with étale coordinates, the theorem gives definability
of transported period graphs for these modules.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodmixed)

</details>

<a name="periodkatz"></a>

<details>
<summary>From nilpotent curvature to logarithmic period charts · <code>PeriodKatz</code></summary>

[Lean source](../PeriodKatz.lean) · [Supporting files](../PeriodKatz/)

For a flat rational system with nonzero denominator, `NilModel` supplies uniform nilpotence of the coordinate curvatures modulo primes. This hypothesis gives logarithmic charts on the principal open and quasi-unipotent transverse monodromy on locally dominant models.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodkatz)

</details>

<a name="periodnearby"></a>

<details>
<summary>Rational exponents of transverse Euler operators · <code>PeriodNearby</code></summary>

[Lean source](../PeriodNearby.lean) · [Supporting files](../PeriodNearby/)

[`SharpPeriods.Nearby.periods`](../PeriodNearby/Theorem.lean) handles algebraic
connections on implicit étale patches. Start with a finite generic
extension of a rational function field. Restrict the connection to
that field and choose a principal realization in a generic basis.
On a projective atlas for the denominator, each transverse system
may be built by the rules in [Origin](../PeriodNearby/Origin.lean).

[PeriodNearby/Filtration](../PeriodNearby/Filtration.lean) · [PeriodNearby/Morphisms](../PeriodNearby/Morphisms.lean) · [PeriodNearby/Extension](../PeriodNearby/Extension.lean) · [PeriodNearby/Valued](../PeriodNearby/Valued.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodnearby)

</details>

<a name="periodspecializationcenter"></a>

<details>
<summary>Conic relations modulo primes · <code>PeriodSpecializationCenter</code></summary>

[Lean source](../PeriodSpecializationCenter.lean) · [Supporting files](../PeriodSpecializationCenter/)

For a Weyl module in $n$ variables, the conic Frobenius criterion requires a nonzero homogeneous arithmetic relation on any $n+1$ phase coordinates. Positions have weight zero and momenta weight one. The integral model may depend on the vector and relation.

[periodspecializationpush](#periodspecializationpush) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodspecializationcenter)

</details>

<a name="periodspecializationoperators"></a>

<details>
<summary>Integral Noetherianity for differential operators · <code>PeriodSpecializationOperators</code></summary>

[Lean source](../PeriodSpecializationOperators.lean) · [Supporting files](../PeriodSpecializationOperators/)

`SharpPeriods.SpecializationOperators.verified` works
over a Noetherian commutative coefficient ring and a finite set
of linear operators whose pairwise commutators are scalars.

[periodspecializationcenter](#periodspecializationcenter) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodspecializationoperators)

</details>

<a name="periodweylextension"></a>

<details>
<summary>Adding a Weyl coordinate · <code>PeriodWeylExtension</code></summary>

[Lean source](../PeriodWeylExtension.lean) · [Supporting files](../PeriodWeylExtension/)

[Model](../PeriodWeylExtension/Model.lean) and [Operators](../PeriodWeylExtension/Operators.lean) describe the polynomial and delta extensions in one new coordinate. [Theorem](../PeriodWeylExtension/Theorem.lean) proves that both preserve the integral Weyl criterion.

</details>

<a name="periodweyllocalization"></a>

<details>
<summary>Principal localization of a Weyl module · <code>PeriodWeylLocalization</code></summary>

[Lean source](../PeriodWeylLocalization.lean) · [Supporting files](../PeriodWeylLocalization/)

[Colimit](../PeriodWeylLocalization/Colimit.lean) and [Fractions](../PeriodWeylLocalization/Fractions.lean) construct the localized module. [Derivative](../PeriodWeylLocalization/Derivative.lean) proves the quotient rule. [Localized](../PeriodWeylLocalization/Localized.lean) and [`WeylLocalization.verified`](../PeriodWeylLocalization.lean) give compatibility with the differential operators and preservation of the integral criterion.

</details>

<a name="periodweylkatz"></a>

<details>
<summary>From Weyl modules to global nilpotence · <code>PeriodWeylKatz</code></summary>

[Lean source](../PeriodWeylKatz.lean) · [Supporting files](../PeriodWeylKatz/)

[Reduction](../PeriodWeylKatz/Reduction.lean), [Frobenius](../PeriodWeylKatz/Frobenius.lean) and [Transfer](../PeriodWeylKatz/Transfer.lean) control the differential operators in positive characteristic. [Criterion](../PeriodWeylKatz/Criterion.lean) gives a uniform nilpotence bound on generators and passes to the function field.

[`WeylKatz.verified`](../PeriodWeylKatz.lean) includes the implication for algebraic bundles with these arithmetic models.

</details>

<a name="periodspecializationtails"></a>

<details>
<summary>The two directions of the integral weight filtration · <code>PeriodSpecializationTails</code></summary>

[Lean source](../PeriodSpecializationTails.lean) · [Supporting files](../PeriodSpecializationTails/)

`SharpPeriods.SpecializationTails.verified` handles a
Weyl pair X, D commuting with finitely many horizontal operators.
Work over a Noetherian ring. Let B be generated under the horizontal
operators and the Euler operator XD. For an integer j, the shift
is the j-th power of X if j is nonnegative and the (−j)-th power
of D otherwise. The filtration V up to degree k is the sum of the
shifted copies of B for j at most k.

[periodspecializationoperators](#periodspecializationoperators) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodspecializationtails)

</details>

<a name="periodspecializationpush"></a>

<details>
<summary>Arithmeticity of coordinate integration and restriction · <code>PeriodSpecializationPush</code></summary>

[Lean source](../PeriodSpecializationPush.lean) · [Supporting files](../PeriodSpecializationPush/)

For a characteristic-zero Weyl module satisfying the [conic Frobenius criterion](#periodspecializationcenter), the kernel and cokernel of a coordinate derivative inherit the criterion for the remaining variables. So do the kernel and cokernel of multiplication by that coordinate. Holonomicity is unnecessary.

[periodspecializationtails](#periodspecializationtails) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodspecializationpush)

</details>

<a name="periodspecializationimage"></a>

<details>
<summary>Arithmeticity of relative affine de Rham cohomology · <code>PeriodSpecializationImage</code></summary>

[Lean source](../PeriodSpecializationImage.lean) · [Supporting files](../PeriodSpecializationImage/)

`SharpPeriods.SpecializationImage.verified` proves
preservation of the [conic Frobenius criterion](#periodspecializationcenter)
under a segment of a horizontal exact sequence and under any
number of relative coordinate integrations.

[periodspecializationpush](#periodspecializationpush) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodspecializationimage)

</details>

## Rational exponents and the canonical filtration

Trace the argument from [Euler eigenvalues](#periodspecializationeuler) to a Bernstein polynomial and then the [rational filtration](#periodspecializationcanonical). The existence theorem here assumes holonomicity and the arithmetic criterion over an uncountable algebraically closed field of characteristic zero.

<a name="periodspecializationkummer"></a>

<details>
<summary>Euler eigenvalues in one variable · <code>PeriodSpecializationKummer</code></summary>

[Lean source](../PeriodSpecializationKummer.lean) · [Supporting files](../PeriodSpecializationKummer/)

`SharpPeriods.SpecializationKummer.verified` gives a
rational Euler eigenvalue for every eigenvector of a Weyl module
on the affine line satisfying the
[conic Frobenius criterion](#periodspecializationcenter).
The coefficient field can be any field of characteristic zero.

[periods](periods.md#periodsplit) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodspecializationkummer)

</details>

<a name="periodspecializationeuler"></a>

<details>
<summary>Rational Euler spectra in arbitrary dimension · <code>PeriodSpecializationEuler</code></summary>

[Lean source](../PeriodSpecializationEuler.lean) · [Supporting files](../PeriodSpecializationEuler/)

`SpecializationEuler.rational` applies to a Weyl module over an uncountable algebraically closed field of characteristic zero. It needs the arithmetic criterion and an exhaustion by countably many finite-dimensional spaces. Every eigenvalue of every coordinate Euler operator is then rational.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodspecializationeuler)

</details>

<a name="periodspecializationdixmier"></a>

<details>
<summary>Resolvents and algebraicity on holonomic modules · <code>PeriodSpecializationDixmier</code></summary>

[Lean source](../PeriodSpecializationDixmier.lean) · [Supporting files](../PeriodSpecializationDixmier/)

`SharpPeriods.SpecializationDixmier.verified` works
over an uncountable algebraically closed field.

`spectrum` concerns an arbitrary linear operator on a nonzero
space exhausted by countably many finite-dimensional subspaces.
Some scalar translate of the operator has a nonzero kernel or
a nonzero cokernel.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodspecializationdixmier)

</details>

<a name="periodspecializationgraded"></a>

<details>
<summary>Bernstein polynomials on the associated graded module · <code>PeriodSpecializationGraded</code></summary>

[Lean source](../PeriodSpecializationGraded.lean) · [Supporting files](../PeriodSpecializationGraded/)

`SharpPeriods.SpecializationGraded.verified` is the closed certificate. An integer filtration is increasing. Multiplying by the normal coordinate lowers the index by one and normal differentiation raises it by one. Tangential Weyl operators preserve it.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodspecializationgraded)

</details>

<a name="periodspecializationinitial"></a>

<details>
<summary>Arithmetic specialization of a Weyl module · <code>PeriodSpecializationInitial</code></summary>

[Lean source](../PeriodSpecializationInitial.lean) · [Supporting files](../PeriodSpecializationInitial/)

`SharpPeriods.SpecializationInitial.verified` certifies the Bernstein results of [`PeriodSpecializationGraded`](#periodspecializationgraded) and two additional theorems. For a Weyl module in at least one variable, `criterion` transfers the conic Frobenius dependence of the original module to the associated graded of an exhaustive filtration generated in degree zero. Over an uncountable algebraically closed field of characteristic zero, `exists_rational` produces such an exhaustive filtration and a split rational Bernstein polynomial for any holonomic module satisfying the arithmetic criterion. Any prescribed finite set of sections can be included in the generating set.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodspecializationinitial)

</details>

<a name="periodspecializationroots"></a>

<details>
<summary>Normalization of rational Bernstein roots · <code>PeriodSpecializationRoots</code></summary>

[Lean source](../PeriodSpecializationRoots.lean) · [Supporting files](../PeriodSpecializationRoots/)

`SharpPeriods.SpecializationRoots.verified` combines the arithmetic Bernstein certificate with a construction of the decreasing rational filtration on a left differential module. Its input is an exhaustive integer Weyl filtration with a split rational Bernstein polynomial. The construction itself uses only characteristic zero.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodspecializationroots)

</details>

<a name="periodspecializationcanonical"></a>

<details>
<summary>Canonical rational specialization · <code>PeriodSpecializationCanonical</code></summary>

[Lean source](../PeriodSpecializationCanonical.lean) · [Supporting files](../PeriodSpecializationCanonical/)

`SharpPeriods.SpecializationCanonical.verified` is a closed certificate of existence, uniqueness, positive division and strictness. The existence implication applies to a holonomic Weyl module satisfying the [arithmetic criterion](#periodspecializationcenter) over an uncountable algebraically closed field of characteristic zero. Uniqueness and strictness apply to any two rationally specializable modules in characteristic zero.

[periodspecializationroots](#periodspecializationroots) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodspecializationcanonical)

</details>

<a name="periodspecializationgraph"></a>

<details>
<summary>Rational specialization along a polynomial · <code>PeriodSpecializationGraph</code></summary>

[Lean source](../PeriodSpecializationGraph.lean) · [Supporting files](../PeriodSpecializationGraph/)

`SharpPeriods.SpecializationGraph.verified` proves that the graph of every polynomial applied to an arithmetic holonomic Weyl module again has both properties. In characteristic zero over an uncountable algebraically closed field, it has a unique [rational Kashiwara–Malgrange filtration](#periodspecializationcanonical). Differential module maps give strict maps of graph filtrations. The equation may have singular zero locus or vanish identically.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodspecializationgraph)

</details>

<a name="periodspecializationgrades"></a>

<details>
<summary>Arithmetic holonomicity on every specialization grade · <code>PeriodSpecializationGrades</code></summary>

[Lean source](../PeriodSpecializationGrades.lean) · [Supporting files](../PeriodSpecializationGrades/)

`SharpPeriods.SpecializationGrades.verified` proves that the tangential differential module of each rational V-grade of an arithmetic holonomic Weyl module is again arithmetic holonomic. The same holds on any finite band of V-steps. The result works on the [direct image under the graph](#periodspecializationgraph) of any polynomial, and may be iterated.

[periodspecializationcanonical](#periodspecializationcanonical) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodspecializationgrades)

</details>

<a name="periodspecializationnearby"></a>

<details>
<summary>Differential nearby and vanishing cycles · <code>PeriodSpecializationNearby</code></summary>

[Lean source](../PeriodSpecializationNearby.lean) · [Supporting files](../PeriodSpecializationNearby/)

`SharpPeriods.SpecializationNearby.verified` combines [arithmetic specialization](#periodspecializationgrades) with the functorial properties of any coherent rational left V-filtration in characteristic zero.

`Exact` constructs the map induced by a differential morphism and proves that it preserves injections, surjections and exactness in the middle of a sequence.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodspecializationnearby)

</details>

<a name="periodspecializationorigin"></a>

<details>
<summary>Specialization of smooth affine cohomology diagrams · <code>PeriodSpecializationOrigin</code></summary>

[Lean source](../PeriodSpecializationOrigin.lean) · [Supporting files](../PeriodSpecializationOrigin/)

`SharpPeriods.SpecializationOrigin.verified` groups the [arithmetic Weyl specialization theorem](#periodspecializationnearby) and its geometric application. On an arbitrary smooth complex affine base with exact differential coordinates, take a finite affine diagram smooth over the base. In every degree, its relative de Rham differential module has canonical rational specialization on the graph of every polynomial in those coordinates. The arithmetic criterion and holonomicity hold on every grade.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodspecializationorigin)

</details>

## Graph filtrations on a smooth base

To pass from a polynomial in chosen coordinates to an arbitrary regular function, follow the [intrinsic affine construction](#periodspecializationaffine) and restriction to smaller opens. The [mixed comparison](#periodspecializationcomparison) tracks Hodge and weight steps when those data are supplied.

<a name="periodspecializationlaurent"></a>

<details>
<summary>Specializing the structure sheaf along an arbitrary regular function · <code>PeriodSpecializationLaurent</code></summary>

[Lean source](../PeriodSpecializationLaurent.lean) · [Supporting files](../PeriodSpecializationLaurent/)

`SharpPeriods.SpecializationLaurent.verified` extends the [affine specialization results](#periodspecializationorigin) from polynomials in the base coordinates to the structure sheaf with **any** function $g$ in a smooth complex affine coordinate ring $R$. The base has an exact coframe, as on a standard smooth chart.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodspecializationlaurent)

</details>

<a name="periodspecializationrelative"></a>

<details>
<summary>Rational graph specialization of a coherent algebraic connection · <code>PeriodSpecializationRelative</code></summary>

[Lean source](../PeriodSpecializationRelative.lean) · [Supporting files](../PeriodSpecializationRelative/)

`SharpPeriods.SpecializationRelative.verified` includes the arithmetic specialization results through `SpecializationLaurent.Claims`. On a smooth affine chart over ℂ with an exact coframe, it constructs the rational Kashiwara–Malgrange filtration for the graph of any regular function and any connection on a finitely generated module. It works over the whole coordinate ring. The jumps lie on a discrete rational grid, and the shifted Euler operator has a uniform nilpotence exponent at each grade. The proof uses the left-module convention with operator ∂ₜt − α on the grade at α.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodspecializationrelative)

</details>

<a name="periodspecializationbasechange"></a>

<details>
<summary>Étale transport of rational graph filtrations · <code>PeriodSpecializationBaseChange</code></summary>

[Lean source](../PeriodSpecializationBaseChange.lean) · [Supporting files](../PeriodSpecializationBaseChange/)

`SharpPeriods.SpecializationBaseChange.verified` includes `SpecializationRelative.Claims`. For a formally étale map of complex algebras with smooth source, it proves compatibility of the rational graph filtrations with semilinear maps of coherent coefficient modules. If the image generates the target module, the span over the target ring of the image of each step is exactly the corresponding target step. This applies to étale pullback and restriction to open subschemes.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodspecializationbasechange)

</details>

<a name="periodspecializationaffine"></a>

<details>
<summary>Graph specialization on a smooth affine base · <code>PeriodSpecializationAffine</code></summary>

[Lean source](../PeriodSpecializationAffine.lean) · [Supporting files](../PeriodSpecializationAffine/)

`SharpPeriods.SpecializationAffine.verified` constructs the rational filtration on the graph of any regular function with coefficients in any finitely generated module with flat connection over a smooth complex algebra. It includes the étale change-of-ring theorem and gives strict positive division for projective coefficient modules with saturated flags. No global coordinate frame or hypothesis on the zero divisor is required.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodspecializationaffine)

</details>

<a name="periodspecializationsheaf"></a>

<details>
<summary>Rational specialization on the smooth affine site · <code>PeriodSpecializationSheaf</code></summary>

[Lean source](../PeriodSpecializationSheaf.lean) · [Supporting files](../PeriodSpecializationSheaf/)

`SharpPeriods.SpecializationSheaf.verified` applies to algebraic bundles with connection on a smooth scheme over ℂ. For every affine open and every regular function there, the canonical graph filtration on regular sections exists. It has coherent steps over the order-zero specialization operators, a rational grid and uniform nilpotence at each grade. Restriction to a smaller affine open takes the sections on either side of any jump to generators of the corresponding local sections.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodspecializationsheaf)

</details>

<a name="periodspecializationpiece"></a>

<details>
<summary>Specialized tangential differential modules · <code>PeriodSpecializationPiece</code></summary>

[Lean source](../PeriodSpecializationPiece.lean) · [Supporting files](../PeriodSpecializationPiece/)

`SharpPeriods.SpecializationPiece.verified` treats the actual rational grades of the intrinsic graph filtration over smooth affine complex algebras. The grade is the image of the step Vᵅ modulo the union of the higher steps. It is supported on the zero locus of the regular function.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodspecializationpiece)

</details>

<a name="periodspecializationflags"></a>

<details>
<summary>Weight, Hodge and specialization filtrations · <code>PeriodSpecializationFlags</code></summary>

[Lean source](../PeriodSpecializationFlags.lean) · [Supporting files](../PeriodSpecializationFlags/)

`SharpPeriods.SpecializationFlags.verified` applies to specified graded-polarizable data on a smooth geometric realization. It includes the intrinsic graph-specialization certificate for general vector bundles.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodspecializationflags)

</details>

<a name="periodspecializationmonodromy"></a>

<details>
<summary>Relative monodromy on algebraic specialization grades · <code>PeriodSpecializationMonodromy</code></summary>

[Lean source](../PeriodSpecializationMonodromy.lean) · [Supporting files](../PeriodSpecializationMonodromy/)

`SharpPeriods.SpecializationMonodromy.verified` constructs the unique relative monodromy filtration on every rational grade of the graph module for a smooth realization with specified graded-polarizable mixed data. It allows every nondecreasing assignment of integer centers to the initial weights, including the different shifts for nearby and vanishing cycles. The grade, its tangential connection and the operator N are the explicit ones in `SpecializationPiece`.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodspecializationmonodromy)

</details>

<a name="periodspecializationcomparison"></a>

<details>
<summary>Mixed comparison including every regular graph specialization · <code>PeriodSpecializationComparison</code></summary>

[Lean source](../PeriodSpecializationComparison.lean) · [Supporting files](../PeriodSpecializationComparison/)

`SharpPeriods.SpecializationComparison.verified` specializes the algebraic, filtered and derived comparison to `GeometricGlobal.image P d` for the same stable relative system on its given smooth base. It also includes the intrinsic specialization, arithmetic origin, relative monodromy and abstract operation certificates.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodspecializationcomparison)

</details>

## Restriction and nearby cycles on a hypersurface

For a smooth equation, read the [variation exact sequence](#periodspecializationexact) to identify the kernel and cokernel of multiplication by the equation. The [Betti comparison](#periodtransversebetti) requires a smooth flat bundle and simple zeros.

<a name="periodspecializationexact"></a>

<details>
<summary>Restriction of a singular differential module · <code>PeriodSpecializationExact</code></summary>

[Lean source](../PeriodSpecializationExact.lean) · [Supporting files](../PeriodSpecializationExact/) · `SharpPeriods.SpecializationExact.verified`

For a left differential module `N` and a smooth equation `g`, it proves
the horizontal exact sequence

```text
0 → ker(g on N) → φ₁ N → ψ₁ N → N/gN → 0.
```

Here the middle objects are sections supported on the hypersurface in
graph grades zero and one.

[Saito (guide)](https://arxiv.org/pdf/1605.00435) · [periodspecialization](#periodspecialization) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodspecializationexact)

</details>

<a name="periodspecializationcycles"></a>

<details>
<summary>Differential modules on a hypersurface · <code>PeriodSpecializationCycles</code></summary>

[Lean source](../PeriodSpecializationCycles.lean) · [Supporting files](../PeriodSpecializationCycles/)

`SharpPeriods.SpecializationCycles.verified` identifies
the differential modules obtained as the kernel and cokernel of
unipotent variation. It uses the
[horizontal exact sequence](#periodspecializationexact)
without any ambient finite-rank assumption.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodspecializationcycles)

</details>

<a name="periodspecializationsmooth"></a>

<details>
<summary>Ordinary connections and unipotent nearby cycles · <code>PeriodSpecializationSmooth</code></summary>

[Lean source](../PeriodSpecializationSmooth.lean) · [Supporting files](../PeriodSpecializationSmooth/)

[`SharpPeriods.SpecializationSmooth.verified`](../PeriodSpecializationSmooth/Theorem.lean)
identifies the algebraic module on a smooth hypersurface obtained from
the unipotent graph grade. It also identifies the actions of tangent
vector fields. The input is the graph filtration, its positive
strictness and its discreteness below grade one. The ambient source
module is finite over the ring of functions.

[PeriodSpecializationSmooth/Ordinary](../PeriodSpecializationSmooth/Ordinary.lean) · [PeriodSpecializationSmooth/Restriction](../PeriodSpecializationSmooth/Restriction.lean) · [PeriodSpecializationSmooth/Action](../PeriodSpecializationSmooth/Action.lean) · [Saito (guide)](https://arxiv.org/pdf/1605.00435) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodspecializationsmooth)

</details>

<a name="periodspecializationetale"></a>

<details>
<summary>Smooth graph restrictions · <code>PeriodSpecializationEtale</code></summary>

[Lean source](../PeriodSpecializationEtale.lean) · [Supporting files](../PeriodSpecializationEtale/)

[SpecializationEtale.verified](../PeriodSpecializationEtale/Theorem.lean) uses [exact differential coordinates](../PeriodSpecializationEtale/Coordinates.lean) on a smooth affine chart. They give an étale map. In characteristic zero a map from another smooth affine variety into that chart has graph cut out in the product by successive principal hypersurfaces and one principal open restriction.

[PeriodSpecializationEtale/Sequence](../PeriodSpecializationEtale/Sequence.lean) · [PeriodSpecializationEtale/Frame](../PeriodSpecializationEtale/Frame.lean) · [PeriodSpecializationEtale/Cartier](../PeriodSpecializationEtale/Cartier.lean) · [PeriodSpecializationEtale/Cut](../PeriodSpecializationEtale/Cut.lean) · [PeriodSpecializationEtale/Face](../PeriodSpecializationEtale/Face.lean) · [PeriodSpecializationEtale/Section](../PeriodSpecializationEtale/Section.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodspecializationetale)

</details>

<a name="periodspecializationmodules"></a>

<details>
<summary>Algebraic pullbacks through nearby cycles · <code>PeriodSpecializationModules</code></summary>

[Lean source](../PeriodSpecializationModules.lean) · [Supporting files](../PeriodSpecializationModules/) · `SharpPeriods.SpecializationModules.verified`

On a smooth complex affine chart, `Differential` is a module with a flat
action of algebraic vector fields. `Change` gives tensor base change and
transports the connection as a one-form. `Model` records its matrix in
a finite free basis. The `model` construction uses the actual covariant
derivatives of that basis and an exact differential coframe.

[periodspecialization](#periodspecialization) · [periodspecializationsmooth](#periodspecializationsmooth) · [periodspecializationetale](#periodspecializationetale) · [Saito (1990)](https://ems.press/journals/prims/articles/3552) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodspecializationmodules)

</details>

<a name="periodtransversespecialization"></a>

<details>
<summary>Restriction to smooth divisors · <code>PeriodTransverseSpecialization</code></summary>

[Lean source](../PeriodTransverseSpecialization.lean) · [Supporting files](../PeriodTransverseSpecialization/)

The closed certificate is `SharpPeriods.TransverseSpecialization.verified`. Its
`specialization` field includes the [comparison for arbitrary regular
functions](#periodspecializationcomparison).

For smooth complex algebras an affine divisor is specified by a surjection
$R\to S$ whose kernel is generated by a nonzero divisor $g$.
The conormal sequence gives a vector field $d$ with $dg=1+cg$.
Every vector field on the divisor lifts to one annihilating $g$.
For any flat finite projective module $L$ the graph filtration satisfies
$V^1=L[\partial_t]$, every grade below one vanishes, and
$\partial_t t-1=0$ on the grade at one. Thus only the unipotent nearby
grade remains among the nearby and vanishing indices $[0,1]$.

[PeriodTransverseSpecialization/Geometric](../PeriodTransverseSpecialization/Geometric.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodtransversespecialization)

</details>

<a name="periodtransversebetti"></a>

<details>
<summary>Nearby cycles on a smooth transverse divisor · <code>PeriodTransverseBetti</code></summary>

[Lean source](../PeriodTransverseBetti.lean) · [Supporting files](../PeriodTransverseBetti/)

[Theorem](../PeriodTransverseBetti/Theorem.lean) proves the closed certificate
`SharpPeriods.TransverseBetti.verified`. It includes the
[mixed inverse image certificate](hodge.md#periodmixedinverseimage).
For a smooth flat bundle the transversality hypothesis is `SimpleZeros V g`. At each
complex zero of the regular function $g$ on the smooth affine open $V$,
some algebraic vector field differentiates $g$ to a nonzero value.

[PeriodTransverseBetti/Logarithm](../PeriodTransverseBetti/Logarithm.lean) · [PeriodTransverseBetti/Image](../PeriodTransverseBetti/Image.lean) · [PeriodTransverseBetti/Realization](../PeriodTransverseBetti/Realization.lean) · [PeriodTransverseBetti/Monodromy](../PeriodTransverseBetti/Monodromy.lean) · [PeriodTransverseBetti/Shifts](../PeriodTransverseBetti/Shifts.lean) · [PeriodTransverseBetti/SmoothFiber](../PeriodTransverseBetti/SmoothFiber.lean) · [PeriodTransverseBetti/Divisor](../PeriodTransverseBetti/Divisor.lean) · [PeriodTransverseBetti/Analytic](../PeriodTransverseBetti/Analytic.lean) · [PeriodTransverseBetti/Filtrations](../PeriodTransverseBetti/Filtrations.lean) · [PeriodTransverseBetti/Normalized](../PeriodTransverseBetti/Normalized.lean) · [PeriodTransverseBetti/Products](../PeriodTransverseBetti/Products.lean) · [periodspecializationcomparison](#periodspecializationcomparison) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodtransversebetti)

</details>

## Regular singularities on strata and at infinity

[Generic freeness](#periodspecializationholonomic) gives an open where a holonomic module is a bundle. To control its singularities along curves, check the [category hypotheses](#periodspecializationcategory), especially extension across a missing point. The [curve test](#periodspecializationboundary) includes places at infinity.

<a name="periodspecializationdimension"></a>

<details>
<summary>Polynomial elimination on a cotangent chart · <code>PeriodSpecializationDimension</code></summary>

[Lean source](../PeriodSpecializationDimension.lean) · [Supporting files](../PeriodSpecializationDimension/)

`SharpPeriods.SpecializationDimension.verified` bounds Krull dimension from below by the number of algebraically independent elements in a finite type algebra over a field. On a smooth chart with $n$ exact differential coordinates, each symbol satisfies a nonzero polynomial relation over the chart on any closed cotangent subset of dimension at most $n$.

[periodspecializationholonomic](#periodspecializationholonomic) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodspecializationdimension)

</details>

<a name="periodspecializationfree"></a>

<details>
<summary>Generic freeness for differential modules · <code>PeriodSpecializationFree</code></summary>

[Lean source](../PeriodSpecializationFree.lean) · [Supporting files](../PeriodSpecializationFree/)

`SharpPeriods.SpecializationFree.verified` isolates
the algebraic argument for finite rank without an order filtration.
Let A be a domain and N a module generated under finitely many
additive operators satisfying the product rule. If independent
families over A have bounded size, then N is free of finite rank
after a single principal localization at a nonzero element.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodspecializationfree)

</details>

<a name="periodspecializationholonomic"></a>

<details>
<summary>Ordinary locus of a holonomic differential module · <code>PeriodSpecializationHolonomic</code></summary>

[Lean source](../PeriodSpecializationHolonomic.lean) · [Supporting files](../PeriodSpecializationHolonomic/)

`SharpPeriods.SpecializationHolonomic.verified` proves
that a differential module on an integral smooth affine complex
chart with an exact coframe becomes finite free on a nonempty
principal open if it has a good filtration with characteristic
variety of dimension at most the chart dimension. See
[Saito, *A young person's guide to mixed Hodge modules*, §B.1](https://arxiv.org/pdf/1605.00435)
for the filtered differential-module setting.

[periodspecializationdimension](#periodspecializationdimension) · [periodspecializationcategory](#periodspecializationcategory) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodspecializationholonomic)

</details>

<a name="periodspecialization"></a>

<details>
<summary>Strict rational specialization of a boundary extension · <code>PeriodSpecialization</code></summary>

[Lean source](../PeriodSpecialization.lean) · [Supporting files](../PeriodSpecialization/)

[`SharpPeriods.Specialization.verified`](../PeriodSpecialization/Theorem.lean)
proves a local criterion for an algebraic connection to have a logarithmic
lattice with rational exponents. The inputs concern the filtered extension.
Finite generation, spanning on the puncture and the residue annihilator of
the logarithmic lattice are conclusions. The construction applies to a
smooth hypersurface with a chosen normal derivative, including a point on
a smooth curve.

[PeriodSpecialization/Localization](../PeriodSpecialization/Localization.lean) · [PeriodSpecialization/Coherence](../PeriodSpecialization/Coherence.lean) · [PeriodSpecialization/Nilpotence](../PeriodSpecialization/Nilpotence.lean) · [PeriodSpecialization/Interval](../PeriodSpecialization/Interval.lean) · [PeriodSpecialization/Jets](../PeriodSpecialization/Jets.lean) · [PeriodSpecialization/Order](../PeriodSpecialization/Order.lean) · [PeriodSpecialization/Graph](../PeriodSpecialization/Graph.lean) · [PeriodSpecialization/Weights](../PeriodSpecialization/Weights.lean) · [PeriodSpecialization/Extension](../PeriodSpecialization/Extension.lean) · [Saito (guide)](https://arxiv.org/pdf/1605.00435) · [PeriodSpecialization/Curve](../PeriodSpecialization/Curve.lean) · [Saito (1990)](https://ems.press/journals/prims/articles/3552) · [Saito (definition)](https://arxiv.org/pdf/1307.2140) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodspecialization)

</details>

<a name="periodspecializationtraits"></a>

<details>
<summary>Algebraizing all the places in the curve test · <code>PeriodSpecializationTraits</code></summary>

[Lean source](../PeriodSpecializationTraits.lean) · [Supporting files](../PeriodSpecializationTraits/)

[`SharpPeriods.SpecializationTraits.verified`](../PeriodSpecializationTraits/Theorem.lean)
proves that the algebraic maps into the fraction field used by
[`CurveTest.Test`](../PeriodCurveTest/Trait.lean) all come from smooth
punctured affine curves. The source algebra of the map must be of finite
type. The curve may have poles in its map to the original affine chart,
or its image may lie in a proper closed subset.

[PeriodSpecializationTraits/Normalization](../PeriodSpecializationTraits/Normalization.lean) · [PeriodSpecializationTraits/Center](../PeriodSpecializationTraits/Center.lean) · [PeriodSpecializationTraits/Etale](../PeriodSpecializationTraits/Etale.lean) · [PeriodSpecializationTraits/Chart](../PeriodSpecializationTraits/Chart.lean) · [PeriodSpecializationTraits/Shrink](../PeriodSpecializationTraits/Shrink.lean) · [PeriodSpecializationTraits/Realize](../PeriodSpecializationTraits/Realize.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodspecializationtraits)

</details>

<a name="periodspecializationboundary"></a>

<details>
<summary>The curve test including infinity · <code>PeriodSpecializationBoundary</code></summary>

[Lean source](../PeriodSpecializationBoundary.lean) · [Supporting files](../PeriodSpecializationBoundary/)

`SharpPeriods.SpecializationBoundary.verified` gives the
affine curve argument and its application to the actual covariant
derivatives of a free basis. The conclusion
`CurveTest.Test t (Variation.matrix P.connection d e)` concerns all
maps into the function field of a smooth algebraic curve and all
algebraic places in `CurveTest.Trait`. At each place it produces a
full, finite logarithmic lattice whose residue is annihilated by a
product of rational linear factors.

[periodspecializationmodules](#periodspecializationmodules) · [periodspecialization](#periodspecialization) · [periodspecializationtraits](#periodspecializationtraits) · [Saito (1990)](https://ems.press/journals/prims/articles/3552) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodspecializationboundary)

</details>

<a name="periodspecializationcategory"></a>

<details>
<summary>Smooth strata in an algebraic specialization category · <code>PeriodSpecializationCategory</code></summary>

[Lean source](../PeriodSpecializationCategory.lean) · [Supporting files](../PeriodSpecializationCategory/)

Assume the abelian category satisfies `SpecializationCategory.Operations`. On smooth strata where an object restricts to a finite rank vector bundle with connection, `verified` gives regular singularities with rational exponents, including at infinity, and definability of the specified continuation relations.

[Saito (1990)](https://ems.press/journals/prims/articles/3552) · [Saito (guide)](https://arxiv.org/pdf/1605.00435) · [periodspecializationexact](#periodspecializationexact) · [periodspecializationbundle](#periodspecializationbundle) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodspecializationcategory)

</details>

<a name="periodspecializationbundle"></a>

<details>
<summary>Specialization of a scheme connection · <code>PeriodSpecializationBundle</code></summary>

[Lean source](../PeriodSpecializationBundle.lean) · [Supporting files](../PeriodSpecializationBundle/) · `SharpPeriods.SpecializationBundle.verified`

The input is a smooth complex scheme with a locally free sheaf of finite type
and an algebraic connection, as in
[PeriodAlgebraicBundle](comparison.md#periodalgebraicbundle).

[periodspecializationmodules](#periodspecializationmodules) · [periodspecializationboundary](#periodspecializationboundary) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodspecializationbundle)

</details>

<a name="periodspecializationstrata"></a>

<details>
<summary>Holonomic specialization on a finite partition · <code>PeriodSpecializationStrata</code></summary>

[Lean source](../PeriodSpecializationStrata.lean) · [Supporting files](../PeriodSpecializationStrata/)

`SharpPeriods.SpecializationStrata.verified` gives a simultaneous
partition of the spectrum of a smooth framed complex affine chart for
any finite list of objects admitting the
[categorical specialization operations](#periodspecializationcategory).
The holonomicity assumption is the usual dimension bound on a good
filtration on integral framed charts. The same proof applies under
the weaker generic freeness hypothesis `FreeLocus`.

[periodspecializationholonomic](#periodspecializationholonomic) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodspecializationstrata)

</details>

## Logarithmic lattices and Betti transport

Start with the [disc equation](#periodboundarydisc) for the sign convention on rows and columns. Choose a residue interval for the [Deligne lattice](#periodboundarylattice), then compare the residue on a unipotent cover with [transport on relative cohomology](#periodboundarytransport).

<a name="periodboundaryregular"></a>

<details>
<summary>From algebraic curves to all meromorphic discs · <code>PeriodBoundaryRegular</code></summary>

[Lean source](../PeriodBoundaryRegular.lean) · [Supporting files](../PeriodBoundaryRegular/)

`SharpPeriods.BoundaryRegular.verified` starts with a matrix
one-form on a finite-type complex algebra and the algebraic curve
condition `CurveTest.Test`. Along **every** point over the field of
convergent meromorphic germs it proves rational regular singularity.
The point may approach infinity or run entirely inside a singular
locus. For an analytic punctured-disc representative, the result
gives actual fundamental solutions, quasi-unipotent monodromy, and
charts for the Deligne lattice from
[PeriodBoundaryLattice](#periodboundarylattice).
No algebraic equation for the input disc is required.

[PeriodBoundaryRegular/Gauge](../PeriodBoundaryRegular/Gauge.lean) · [PeriodBoundaryRegular/Hull](../PeriodBoundaryRegular/Hull.lean) · [PeriodBoundaryRegular/Adic](../PeriodBoundaryRegular/Adic.lean) · [PeriodBoundaryRegular/Theorem](../PeriodBoundaryRegular/Theorem.lean) · [comparison](comparison.md#periodrelativebettidisc) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodboundaryregular)

</details>

<a name="periodboundarydisc"></a>

<details>
<summary>The logarithmic frame of a disc equation · <code>PeriodBoundaryDisc</code></summary>

[Lean source](../PeriodBoundaryDisc.lean) · [Supporting files](../PeriodBoundaryDisc/)

`SharpPeriods.BoundaryDisc.verified` collects the results.
They concern a genuine invertible fundamental solution $Y(w)$
on $\operatorname{Re} w\lt c$ with $z=\exp w$ and
$Y(w+2\pi i)=Y(w)M$. The original equation is
$\partial_w Y=A(\exp w)Y$. The development includes rank zero.

[PeriodBoundaryDisc/Deck](../PeriodBoundaryDisc/Deck.lean) · [PeriodBoundaryDisc/Theorem](../PeriodBoundaryDisc/Theorem.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodboundarydisc)

</details>

<a name="periodboundarylattice"></a>

<details>
<summary>Normalized Deligne extension on a disc · <code>PeriodBoundaryLattice</code></summary>

[Lean source](../PeriodBoundaryLattice.lean) · [Supporting files](../PeriodBoundaryLattice/)

The assembled statement is `SharpPeriods.BoundaryLattice.verified`.
Write $O$ for convergent holomorphic germs at zero, $K$ for their
fraction field and $t$ for the coordinate. Allowed residue eigenvalues
lie in a subset $S$ of the rationals. One can take
$[a,a+1)$ or $(a,a+1]$ for any rational $a$. In the unipotent case
one can use $`\{0\}`$.

[PeriodBoundaryLattice/Uniqueness](../PeriodBoundaryLattice/Uniqueness.lean) · [PeriodBoundaryLattice/Connection](../PeriodBoundaryLattice/Connection.lean) · [PeriodBoundaryLattice/Meromorphic](../PeriodBoundaryLattice/Meromorphic.lean) · [periodboundarydisc](#periodboundarydisc) · [PeriodBoundaryLattice/Spectrum](../PeriodBoundaryLattice/Spectrum.lean) · [PeriodBoundaryLattice/Theorem](../PeriodBoundaryLattice/Theorem.lean) · [periodboundaryflag](#periodboundaryflag) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodboundarylattice)

</details>

<a name="periodboundarycyclic"></a>

<details>
<summary>Cyclic descent of the Deligne extension · <code>PeriodBoundaryCyclic</code></summary>

[Lean source](../PeriodBoundaryCyclic.lean) · [Supporting files](../PeriodBoundaryCyclic/) · `SharpPeriods.BoundaryCyclic.verified`

The ring `O` consists of convergent complex analytic germs at zero. Its fraction field `K` consists of the meromorphic germs. The connection on rows is $v\mapsto \theta v+vA$, with $\theta=z\partial_z$.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodboundarycyclic)

</details>

<a name="periodboundarytransport"></a>

<details>
<summary>The residue and the actual transport on relative cohomology · <code>PeriodBoundaryTransport</code></summary>

[Lean source](../PeriodBoundaryTransport.lean) · [Supporting files](../PeriodBoundaryTransport/)

`SharpPeriods.BoundaryTransport.verified` realizes the logarithmic fundamental solution along a meromorphic germ as a flat frame of the pullback of the relative Betti system. Local uniqueness of the horizontal differential equation identifies its columns with the solutions in algebraic bundle charts. A sufficiently small disc admits this construction. The rank-dependent exponent from `RelativeBetti.Monodromy` always gives a power cover with nilpotent residue.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodboundarytransport)

</details>

<a name="periodboundaryresidue"></a>

<details>
<summary>Variable logarithmic gauges · <code>PeriodBoundaryResidue</code></summary>

[Lean source](../PeriodBoundaryResidue.lean) · [Supporting files](../PeriodBoundaryResidue/)

`SharpPeriods.BoundaryResidue.verified` proves `Claims` on every meromorphic curve of every accepted realization. `Frame` describes an invertible meromorphic gauge after any positive power covering. In that gauge the Euler connection matrix is holomorphic and its value at zero is nilpotent.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodboundaryresidue)

</details>

## Freeness and relative monodromy

[C1 and C2](#periodboundarymixed) test two different properties. C1 asks for free Hodge grades on the weight grades of the extended lattice after unipotent base change. C2 asks for the relative monodromy filtration on the rational stalk. The [rank-two example](#periodboundaryflag) shows how C1 can fail even when both lines extend.

<a name="periodboundarymixed"></a>

<details>
<summary>Boundary flags for a smooth mixed realization · <code>PeriodBoundaryMixed</code></summary>

[Lean source](../PeriodBoundaryMixed.lean) · [Supporting files](../PeriodBoundaryMixed/)

`SharpPeriods.BoundaryMixed.verified` applies to any `PerverseMorphisms.Flags` on a regular realization of the rational relative direct image. It also applies to an accepted `MixedFlags.System`. The Betti flags are the specified flags throughout. Their local generators come from algebraic sections on actual bundle charts. Exhaustiveness and uniform bounds on the Hodge indices follow from purity on each weight grade.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodboundarymixed)

</details>

<a name="periodboundaryflag"></a>

<details>
<summary>Freeness on the boundary of a curve · <code>PeriodBoundaryFlag</code></summary>

[Lean source](../PeriodBoundaryFlag.lean) · [Supporting files](../PeriodBoundaryFlag/)

[Theorem](../PeriodBoundaryFlag/Theorem.lean) proves `SharpPeriods.BoundaryFlag.verified`.
This is the local linear algebra of the freeness condition in
[Saito, Remarks 3.2(ii)–(iv)](https://arxiv.org/pdf/1307.2140).
The lattice is given here. Its analytic construction is a separate
step.

[PeriodBoundaryFlag/Grades](../PeriodBoundaryFlag/Grades.lean) · [PeriodBoundaryFlag/Reduction](../PeriodBoundaryFlag/Reduction.lean) · [PeriodBoundaryFlag/Fraction](../PeriodBoundaryFlag/Fraction.lean) · [PeriodBoundaryFlag/Bases](../PeriodBoundaryFlag/Bases.lean) · [PeriodBoundaryFlag/Ramification](../PeriodBoundaryFlag/Ramification.lean) · [PeriodBoundaryFlag/Comparison](../PeriodBoundaryFlag/Comparison.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodboundaryflag)

</details>

<a name="periodboundaryspaces"></a>

<details>
<summary>Extending meromorphic subspaces · <code>PeriodBoundarySpaces</code></summary>

[Lean source](../PeriodBoundarySpaces.lean) · [Supporting files](../PeriodBoundarySpaces/)

`SharpPeriods.BoundarySpaces.verified` connects vector spaces over the field of convergent meromorphic germs to actual complex fibers. `Realizes L V` means that finitely many meromorphic vectors span `L` and, on a sufficiently small punctured disc, span the varying subspace `V`. The comparison detects equality and inclusion and commutes with sums, intersections, meromorphic matrix multiplication, and substitution of a nonconstant holomorphic parameter fixing zero.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodboundaryspaces)

</details>

<a name="periodboundarypull"></a>

<details>
<summary>Freeness on ramified discs · <code>PeriodBoundaryPull</code></summary>

[Lean source](../PeriodBoundaryPull.lean) · [Supporting files](../PeriodBoundaryPull/)

`SharpPeriods.BoundaryPull.verified` connects
[Deligne lattices](#periodboundarylattice) and the
[double quotient test](#periodboundaryflag).
For increasing $W$ and decreasing $F$ on a meromorphic vector
space, `Strict P F W` takes the intersections of the two filtrations
with the actual holomorphic lattice $P$ and requires freeness of
every $\operatorname{Gr}^p_F\operatorname{Gr}^W_i P$.

[PeriodBoundaryPull/Parameter](../PeriodBoundaryPull/Parameter.lean) · [PeriodBoundaryPull/Comparison](../PeriodBoundaryPull/Comparison.lean) · [PeriodBoundaryPull/Theorem](../PeriodBoundaryPull/Theorem.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodboundarypull)

</details>

<a name="periodboundaryextension"></a>

<details>
<summary>Testing mixed boundary behavior on the original disc · <code>PeriodBoundaryExtension</code></summary>

[Lean source](../PeriodBoundaryExtension.lean) · [Supporting files](../PeriodBoundaryExtension/) · `SharpPeriods.BoundaryExtension.verified`

Fix a regular realization of the relative Betti system and accepted Hodge and weight flags. The statement also specializes to `PerverseMorphisms.Flags`.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodboundaryextension)

</details>

<a name="periodboundaryconnection"></a>

<details>
<summary>Logarithmic transversality of the given Hodge filtration · <code>PeriodBoundaryConnection</code></summary>

[Lean source](../PeriodBoundaryConnection.lean) · [Supporting files](../PeriodBoundaryConnection/)

`SharpPeriods.BoundaryConnection.verified` treats every meromorphic field point and every local logarithmic chart of the specified mixed realization.

`Griffiths` contracts the actual algebraic connection against the Euler derivation on germs. Algebraic Griffiths transversality for the Hodge spaces and horizontality of the rational weight spaces extend to their meromorphic spans.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodboundaryconnection)

</details>

<a name="periodboundaryindex"></a>

<details>
<summary>Independence of the weight list · <code>PeriodBoundaryIndex</code></summary>

[Lean source](../PeriodBoundaryIndex.lean) · [Supporting files](../PeriodBoundaryIndex/)

`SharpPeriods.BoundaryIndex.verified` compares finite presentations of an increasing weight filtration with strictly increasing integer centers. They may have different lengths, Hodge depths and zero graded pieces. What is fixed is the entire integer filtration.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodboundaryindex)

</details>

<a name="periodboundaryinvariance"></a>

<details>
<summary>Intrinsic tests on one boundary fiber · <code>PeriodBoundaryInvariance</code></summary>

[Lean source](../PeriodBoundaryInvariance.lean) · [Supporting files](../PeriodBoundaryInvariance/)

`SharpPeriods.BoundaryInvariance.verified` gives the two boundary tests on a single Deligne extension of any regular realization of the same relative Betti system with the same flags. A suitable local chart always exists, with the power of the cover bounded in terms of the rank. `local_iff` compares an arbitrary such chart with the intrinsic condition `BoundaryMixed.Passes`.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodboundaryinvariance)

</details>

## Disc specialization and duality

Use the [left-module indexing convention](#periodboundaryv) to locate the [monodromy eigenspaces](#periodboundarycycles) in the specialization grades. Then follow the two tests through intermediate extension and [duality](#periodboundarydualweights).

<a name="periodboundaryv"></a>

<details>
<summary>Rational specialization on a meromorphic disc · <code>PeriodBoundaryV</code></summary>

[Lean source](../PeriodBoundaryV.lean) · [Supporting files](../PeriodBoundaryV/) · `SharpPeriods.BoundaryV.verified`

The input is the meromorphic Euler matrix of an analytic connection. `Nearby.Regular` means that a finite full lattice is stable under the Euler connection and a product of linear factors with rational roots annihilates its residue. This combines regular singularity with rational exponents.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodboundaryv)

</details>

<a name="periodboundaryeigen"></a>

<details>
<summary>Specialization grades and the ramified central fiber · <code>PeriodBoundaryEigen</code></summary>

[Lean source](../PeriodBoundaryEigen.lean) · [Supporting files](../PeriodBoundaryEigen/) · `SharpPeriods.BoundaryEigen.verified`

Use the full meromorphic $V$-filtration in [PeriodBoundaryV](#periodboundaryv).

`Characters` takes the grade at $\alpha=1+j/e$ to the fiber at zero of the nilpotent lattice on a degree $e$ cover.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodboundaryeigen)

</details>

<a name="periodboundarycycles"></a>

<details>
<summary>The actual nearby monodromy eigenspaces · <code>PeriodBoundaryCycles</code></summary>

[Lean source](../PeriodBoundaryCycles.lean) · [Supporting files](../PeriodBoundaryCycles/)

`SharpPeriods.BoundaryCycles.verified` compares the rational $V$-grades of the localized connection with the nearby cohomology of the specified smooth realization. The indexing and logarithm sign agree with the left-module convention in [Saito, Appendix B.6](https://arxiv.org/pdf/1605.00435).

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodboundarycycles)

</details>

<a name="periodboundarynearby"></a>

<details>
<summary>The two boundary tests on the nearby specialization grades · <code>PeriodBoundaryNearby</code></summary>

[Lean source](../PeriodBoundaryNearby.lean) · [Supporting files](../PeriodBoundaryNearby/)

The closed target is `SharpPeriods.BoundaryNearby.verified`. It treats the specified smooth mixed flags on a regular realization of relative Betti cohomology, including the flags supplied as algebraic filtrations of the left module.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodboundarynearby)

</details>

<a name="periodboundaryminimal"></a>

<details>
<summary>Intermediate extension on the disc · <code>PeriodBoundaryMinimal</code></summary>

[Lean source](../PeriodBoundaryMinimal.lean) · [Supporting files](../PeriodBoundaryMinimal/)

The closed target `SharpPeriods.BoundaryMinimal.verified` proves `Claims` for every rationally specializable meromorphic system on a convergent complex curve germ. The coefficient ring is the actual local ring of holomorphic germs. The differential operator is the ordinary normal derivative of the meromorphic connection.

[Saito (guide)](https://arxiv.org/pdf/1605.00435) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodboundaryminimal)

</details>

<a name="periodboundaryfiltered"></a>

<details>
<summary>Filtered extensions of a connection on the disc · <code>PeriodBoundaryFiltered</code></summary>

[Lean source](../PeriodBoundaryFiltered.lean) · [Supporting files](../PeriodBoundaryFiltered/) · `SharpPeriods.BoundaryFiltered.verified`

The general input is a rationally specializable meromorphic connection on a convergent disc germ and a bounded decreasing exhaustive Hodge filtration satisfying Griffiths transversality. The geometric statement constructs these inputs from every accepted realization and every meromorphic disc of a smooth base chart.

[periodboundarycycles](#periodboundarycycles) · [Saito (guide)](https://arxiv.org/pdf/1605.00435) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodboundaryfiltered)

</details>

<a name="periodboundarycompatibility"></a>

<details>
<summary>Three filtrations at a puncture · <code>PeriodBoundaryCompatibility</code></summary>

[Lean source](../PeriodBoundaryCompatibility.lean) · [Supporting files](../PeriodBoundaryCompatibility/)

The closed target is `SharpPeriods.BoundaryCompatibility.verified` of type `Claims`. It applies to both filtered extensions constructed in [`PeriodBoundaryFiltered`](#periodboundaryfiltered). The third filtration is the restriction of the original flat weight spaces to the chosen differential extension.

[Saito (guide)](https://arxiv.org/pdf/1605.00435) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodboundarycompatibility)

</details>

<a name="periodboundarydual"></a>

<details>
<summary>Duality for meromorphic connections · <code>PeriodBoundaryDual</code></summary>

[Lean source](../PeriodBoundaryDual.lean) · [Supporting files](../PeriodBoundaryDual/)

`SharpPeriods.BoundaryDual.verified` proves `Claims` for the dual connection $-A^{\mathsf t}$. A full lattice pairs integrally with its dual under the ordinary row dot product.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodboundarydual)

</details>

<a name="periodboundarydualweights"></a>

<details>
<summary>The two boundary tests under duality · <code>PeriodBoundaryDualWeights</code></summary>

[Lean source](../PeriodBoundaryDualWeights.lean) · [Supporting files](../PeriodBoundaryDualWeights/)

The closed target `SharpPeriods.BoundaryDualWeights.verified` proves `Claims`.

`Monodromy` dualizes the relative monodromy filtration over any field through a perfect pairing. A nonzero scalar multiple of the transpose has the dual filtration with reversed weights, negated centers in reverse order, and the annihilator of $M_{-j-1}$ at index $j$.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodboundarydualweights)

</details>

## Algebraic arcs and normal crossings

Both tests reduce to [unipotent algebraic arcs](#periodboundarytesting). The number of checks on each arc is finite, but the quantifier over arcs is unrestricted. A [compactification criterion](#periodboundaryoverlap) uses given logarithmic charts and extended steps of each filtration.

<a name="periodboundarydensity"></a>

<details>
<summary>Algebraic curve tests for freeness · <code>PeriodBoundaryDensity</code></summary>

[Lean source](../PeriodBoundaryDensity.lean) · [Supporting files](../PeriodBoundaryDensity/)

`SharpPeriods.BoundaryDensity.verified` proves a reduction from convergent meromorphic germs to algebraic arcs. Start with a finite type complex algebra `R`, a matrix connection satisfying `CurveTest.Test` and two families of submodules of a finite free module. Assume their spans at every meromorphic point are bounded exhaustive filtrations.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodboundarydensity)

</details>

<a name="periodboundarytesting"></a>

<details>
<summary>Testing the two boundary conditions on algebraic arcs · <code>PeriodBoundaryTesting</code></summary>

[Lean source](../PeriodBoundaryTesting.lean) · [Supporting files](../PeriodBoundaryTesting/)

`SharpPeriods.BoundaryTesting.verified` applies to a regular realization of relative cohomology with specified graded-polarizable mixed flags. Both boundary conditions on every meromorphic disc are equivalent to both conditions on all unipotent algebraic arcs in affine bundle charts of any one regular realization with these flags.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodboundarytesting)

</details>

<a name="periodboundarydense"></a>

<details>
<summary>Dense-open testing and finite jets · <code>PeriodBoundaryDense</code></summary>

[Lean source](../PeriodBoundaryDense.lean) · [Supporting files](../PeriodBoundaryDense/)

`SharpPeriods.BoundaryDense.verified` is the closed target. It concerns an accepted smooth mixed realization with the prescribed graded-polarizable flags of a geometric pair.

[periodboundaryoverlap](#periodboundaryoverlap) · [periodboundarypuiseux](#periodboundarypuiseux) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodboundarydense)

</details>

<a name="periodboundarycrossings"></a>

<details>
<summary>Simultaneous contact orders on a normal-crossings chart · <code>PeriodBoundaryCrossings</code></summary>

[Lean source](../PeriodBoundaryCrossings.lean) · [Supporting files](../PeriodBoundaryCrossings/) · `SharpPeriods.BoundaryCrossings.verified`

The chart has a smooth integral coordinate algebra over the complex numbers. A subset of an étale coordinate system marks the divisor. The matrices describe the connection along the marked Euler fields and the remaining coordinate fields.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodboundarycrossings)

</details>

<a name="periodboundaryoverlap"></a>

<details>
<summary>The disc tests on a specified logarithmic compactification · <code>PeriodBoundaryOverlap</code></summary>

[Lean source](../PeriodBoundaryOverlap.lean) · [Supporting files](../PeriodBoundaryOverlap/)

Assume the specified compactification has compatible logarithmic frames, nilpotent residues and individually constant ranks of the flag steps. `BoundaryOverlap.verified` identifies the two disc tests with these conditions.

* Each sum of a Hodge step and a weight step has generic rank at every point.
* Every sum of residues weighted by contact orders has a unique relative monodromy filtration for the given weights. Orders are positive integers on components through the point and zero elsewhere.

[periodboundarycrossings](#periodboundarycrossings) · [Saito (definition)](https://arxiv.org/pdf/1307.2140) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodboundaryoverlap)

</details>

## Pullback and descent of a variation

Distinguish [transport of specified filtrations](#periodboundarymaps) from [construction by descent](#periodboundarytrace). On a proper surjective étale cover, the compared subspaces must agree over each base point. The graded polarizations downstairs are obtained by summing over the sheets.

<a name="periodboundarymaps"></a>

<details>
<summary>Smooth mixed inverse images and admissibility · <code>PeriodBoundaryMaps</code></summary>

[Lean source](../PeriodBoundaryMaps.lean) · [Supporting files](../PeriodBoundaryMaps/) · `SharpPeriods.BoundaryMaps.verified`

Let `i` be an algebraic map of smooth bases, and let `C` identify the relative cycles over the source with the cycles of the target pair at its image, compatibly with continuation. This is the existing `GeometricComparison.Compatible` structure. Both realizations are regular geometric realizations.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodboundarymaps)

</details>

<a name="periodboundaryrestriction"></a>

<details>
<summary>Admissibility from compatible Betti systems · <code>PeriodBoundaryRestriction</code></summary>

[Lean source](../PeriodBoundaryRestriction.lean) · [Supporting files](../PeriodBoundaryRestriction/)

`SharpPeriods.BoundaryRestriction.verified` treats accepted mixed systems with different weight lists and choices of regular realization. The two filtrations must correspond at every integer on the compared fibers. The flat comparison must respect the rational structures. Admissibility pulls back for any scheme map and is equivalent when the map is locally of finite type and its image contains a dense open.

[periodboundarymaps](#periodboundarymaps) · [periodboundaryindex](#periodboundaryindex) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodboundaryrestriction)

</details>

<a name="periodboundarypuiseux"></a>

<details>
<summary>Ramified meromorphic points and surjective scheme covers · <code>PeriodBoundaryPuiseux</code></summary>

[Lean source](../PeriodBoundaryPuiseux.lean) · [Supporting files](../PeriodBoundaryPuiseux/) · `SharpPeriods.BoundaryPuiseux.verified`

Every monic polynomial with meromorphic coefficient germs at the origin splits completely after a power substitution. Analytic coefficients give analytic roots. The ramification index `Alteration.Clusters.common r` depends only on the degree `r` and equals the product of the first `r` factorials.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodboundarypuiseux)

</details>

<a name="periodboundarydescent"></a>

<details>
<summary>Smooth descent of filtrations · <code>PeriodBoundaryDescent</code></summary>

[Lean source](../PeriodBoundaryDescent.lean) · [Supporting files](../PeriodBoundaryDescent/) · `SharpPeriods.BoundaryDescent.verified`

Let $f:X\to Y$ be a smooth surjection of smooth complex bases. A compatible identification of the relative cycles identifies the complex period bundles over $X$. A step on $X$ is `Constant` if the subspace it defines at a point of $Y$ is independent of the lift. An algebraic step descends uniquely if and only if this holds. No rationality of that step is needed.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodboundarydescent)

</details>

<a name="periodboundaryfinite"></a>

<details>
<summary>The generic locus of a finite covering · <code>PeriodBoundaryFinite</code></summary>

[Lean source](../PeriodBoundaryFinite.lean) · [Supporting files](../PeriodBoundaryFinite/)

[Theorem.lean](../PeriodBoundaryFinite/Theorem.lean) gives `SharpPeriods.BoundaryFinite.verified`. For a dominant algebraic map between integral affine schemes of finite type over ℂ, suppose the extension of coordinate rings is algebraic. Equivalently for the application, one can supply an inclusion of the source ring into a field algebraic over the target fraction field, compatible with the ring map. The theorem produces a nonzero element of the target ring. Above its principal open, and after every further nonempty principal restriction, both bases are smooth and the map is finite, étale and surjective.

[periodboundarytrace](#periodboundarytrace) · [PeriodBoundaryFinite/Open](../PeriodBoundaryFinite/Open.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodboundaryfinite)

</details>

<a name="periodboundarycover"></a>

<details>
<summary>Proper étale maps on complex points · <code>PeriodBoundaryCover</code></summary>

[Lean source](../PeriodBoundaryCover.lean) · [Supporting files](../PeriodBoundaryCover/)

[Theorem.lean](../PeriodBoundaryCover/Theorem.lean) gives `SharpPeriods.BoundaryCover.verified`. An étale scheme map over a smooth complex scheme induces a local homeomorphism on complex points. If the scheme map is proper, its map on complex points is a covering with finite fibers. Empty fibers are allowed. There is no global separation or quasi-compactness hypothesis on the base.

[PeriodBoundaryCover/Points](../PeriodBoundaryCover/Points.lean) · [PeriodBoundaryCover/Trace](../PeriodBoundaryCover/Trace.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodboundarycover)

</details>

<a name="periodboundarytrace"></a>

<details>
<summary>Descent of geometric mixed variations by trace · <code>PeriodBoundaryTrace</code></summary>

[Lean source](../PeriodBoundaryTrace.lean) · [Supporting files](../PeriodBoundaryTrace/)

[Theorem.lean](../PeriodBoundaryTrace/Theorem.lean) gives `SharpPeriods.BoundaryTrace.verified`. Let a proper surjective étale map of smooth complex bases carry a rational comparison of the transported cohomology of two geometric pairs. A graded-polarizable rational system accepted upstairs descends if and only if its Hodge and weight **subspaces** agree on each fiber after comparison. Both disc tests are equivalent upstairs and downstairs. The conclusion holds in any of the specified regular perverse realizations. In particular it applies to finite étale covers. The rank or number of sheets need not be constant across the base.

[PeriodBoundaryTrace/Sum](../PeriodBoundaryTrace/Sum.lean) · [PeriodBoundaryTrace/Source](../PeriodBoundaryTrace/Source.lean) · [PeriodBoundaryTrace/Polarization](../PeriodBoundaryTrace/Polarization.lean) · [periodboundarycover](#periodboundarycover) · [periodboundarydescent](#periodboundarydescent) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodboundarytrace)

</details>

<a name="periodboundaryexcision"></a>

<details>
<summary>Proper modifications of a family of pairs · <code>PeriodBoundaryExcision</code></summary>

[Lean source](../PeriodBoundaryExcision.lean) · [Supporting files](../PeriodBoundaryExcision/)

`SharpPeriods.BoundaryExcision.verified` transfers a specified
graded-polarizable system through a proper modification of separated
pairs over the same smooth base. The pairs must be homologically
stable. The marking pulls back exactly and every point of its
complement has a unique preimage. No hypothesis is placed on the
fibers above the marking. The total modification is a continuous
proper map on complex points, for instance the map `Change.ofScheme`
induced by a universally closed scheme morphism.

[periodboundarytrace](#periodboundarytrace) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodboundaryexcision)

</details>

## Quotients and Hodge–Tate systems

For an accepted [Hodge–Tate system](#periodboundarydiagonal), C2 is automatic. To prove C1 for a quotient, check the hypotheses on the [projected subspaces](#periodboundaryprojection). For the [joint quotient in weights zero and two](#periodboundarysum), relations must lie in the lowest weight.

<a name="periodboundarydiagonal"></a>

<details>
<summary>Hodge–Tate specialization and empty weight grades · <code>PeriodBoundaryDiagonal</code></summary>

[Lean source](../PeriodBoundaryDiagonal.lean) · [Supporting files](../PeriodBoundaryDiagonal/)

`SharpPeriods.BoundaryDiagonal.verified` applies to an accepted smooth system for a geometric pair. The test uses its actual Hodge and weight filtrations indexed by all integers. Odd weight grades must vanish, and the Hodge filtration on each grade of weight $n$ must vanish above $n/2$. Purity gives the other half of the Hodge–Tate condition. The chosen indexing of the finite filtration may include empty odd grades.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodboundarydiagonal)

</details>

<a name="periodboundaryprojection"></a>

<details>
<summary>Horizontal maps and projection of boundary flags · <code>PeriodBoundaryProjection</code></summary>

[Lean source](../PeriodBoundaryProjection.lean) · [Supporting files](../PeriodBoundaryProjection/) · `SharpPeriods.BoundaryProjection.verified`

The two pairs are stable over the same smooth base. The input `Map P Q` is a fiberwise cycle map from Q to P preserving the given topological transport. Its transpose `field` maps the cohomology of P to that of Q. Different ranks and noninvertible maps are allowed.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodboundaryprojection)

</details>

<a name="periodboundaryspan"></a>

<details>
<summary>Freeness from several Betti maps · <code>PeriodBoundarySpan</code></summary>

[Lean source](../PeriodBoundarySpan.lean) · [Supporting files](../PeriodBoundarySpan/) · `SharpPeriods.BoundarySpan.verified`

The input includes accepted variations on actual pairs over the same smooth base, and finitely many transport-preserving cycle maps giving jointly surjective maps on cohomology. Ranks and degrees may differ.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodboundaryspan)

</details>

<a name="periodboundarytate"></a>

<details>
<summary>Projection of mixed Tate variations · <code>PeriodBoundaryTate</code></summary>

[Lean source](../PeriodBoundaryTate.lean) · [Supporting files](../PeriodBoundaryTate/) · `SharpPeriods.BoundaryTate.verified`

`Variation` first proves an independent result for arbitrary Hodge steps. Projection by a horizontal cycle map preserves algebraic Griffiths transversality if the projected steps have locally constant rank.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodboundarytate)

</details>

<a name="periodboundarysum"></a>

<details>
<summary>Joint quotients of mixed Tate systems · <code>PeriodBoundarySum</code></summary>

[Lean source](../PeriodBoundarySum.lean) · [Supporting files](../PeriodBoundarySum/) · `SharpPeriods.BoundarySum.verified`

Consider finitely many relative cohomology systems on actual pairs over the same smooth base, with weights zero and two. Supply maps to the target cohomology that respect transport and the integral lattice. Their ranges together must generate the target. Every relation among the images must be supported on the lowest weight spaces of the sources.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodboundarysum)

</details>

## Pinching moving punctured lines

A [labeled normalization](#periodboundarycurves) describes a singular curve by specifying which marked points of a moving punctured line coincide in its image. The [root-of-unity criterion](#periodboundarysplitting) detects rational splitting on a single fiber. Follow [descent for several components](#periodboundaryunion) to remove the labels.

<a name="periodboundarypinching"></a>

<details>
<summary>Moving pinched curves · <code>PeriodBoundaryPinching</code></summary>

[Lean source](../PeriodBoundaryPinching.lean) · [Supporting files](../PeriodBoundaryPinching/)

The closed certificate `SharpPeriods.BoundaryPinching.verified` concerns relative singular homology of actual pairs. Its input consists of a moving punctured line, finitely many distinct continuously varying marks, and a proper map on total spaces that is onto on each fiber. Different points can be identified only in the marked set. The collision pattern and the choice of surviving relative marks must be locally constant in the base. No prior triviality or cohomology comparison is required.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodboundarypinching)

</details>

<a name="periodboundarycurves"></a>

<details>
<summary>Mixed Tate admissibility for moving singular rational curves · <code>PeriodBoundaryCurves</code></summary>

[Lean source](../PeriodBoundaryCurves.lean) · [Supporting files](../PeriodBoundaryCurves/) · `SharpPeriods.BoundaryCurves.verified`

`Presentation M p i` gives a morphism from a moving punctured affine line over the same smooth affine base to the total space of the pair. It is universally closed and onto on complex points. The presentation specifies which marked sections can be identified and which remain in the relative locus. The equivalent geometric conclusions also hold with the more general topological input `Cover`, allowing locally constant patterns. The pair's degree-one stability follows from this input.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodboundarycurves)

</details>

<a name="periodboundaryfamily"></a>

<details>
<summary>Families of pinched affine curves · <code>PeriodBoundaryFamily</code></summary>

[Lean source](../PeriodBoundaryFamily.lean) · [Supporting files](../PeriodBoundaryFamily/) · `SharpPeriods.BoundaryFamily.verified`

Start with an affine smooth complex base, a line with finitely many labeled pole sections removed and at least one labeled auxiliary section. All these sections are pairwise disjoint, expressed by invertibility of their differences on the base. An arbitrary function on the auxiliary labels specifies which sections to identify. Any subset of the resulting labels may be retained as relative marks, including the empty subset.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodboundaryfamily)

</details>

<a name="periodboundarysplitting"></a>

<details>
<summary>Splitting and monodromy on families of singular rational curves · <code>PeriodBoundarySplitting</code></summary>

[Lean source](../PeriodBoundarySplitting.lean) · [Supporting files](../PeriodBoundarySplitting/) · `SharpPeriods.BoundarySplitting.verified`

In degree one the two Tate weights have a rational splitting respecting the Hodge filtration if and only if every ratio

$$\frac{b_j-a_k}{b_i-a_k}$$

is a root of unity for the pairs of sections which have the same image or whose images are both relative marks. Here $a_k$ ranges over the finite poles and $b_i,b_j$ over the labeled sections. The test uses exactly the Betti lattice and Hodge filtration constructed by `BoundaryCurves`.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodboundarysplitting)

</details>

<a name="periodboundarydisjoint"></a>

<details>
<summary>Relative cohomology of disjoint marked components · <code>PeriodBoundaryDisjoint</code></summary>

[Lean source](../PeriodBoundaryDisjoint.lean) · [Supporting files](../PeriodBoundaryDisjoint/) · `SharpPeriods.BoundaryDisjoint.verified`

`Pieces` describes a finite disjoint decomposition with a continuous discrete label. The retraction for each component sends the other components into its marked part. A choice of one marked point in each part suffices for that requirement.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodboundarydisjoint)

</details>

<a name="periodboundarycomponents"></a>

<details>
<summary>Moving curves with several rational components · <code>PeriodBoundaryComponents</code></summary>

[Lean source](../PeriodBoundaryComponents.lean) · [Supporting files](../PeriodBoundaryComponents/)

`SharpPeriods.BoundaryComponents.verified` covers families obtained from finitely many disjoint moving punctured lines. On each line there are finitely many distinct moving auxiliary sections, at least one. A proper map of total spaces is onto in each fiber. Identifications may occur between points of one component or of different components. The collision pattern and the choice of surviving relative marks are locally constant. An empty final marking is allowed.

[periodboundarysum](#periodboundarysum) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodboundarycomponents)

</details>

<a name="periodboundaryrational"></a>

<details>
<summary>Forgetting the labels of a singular rational curve · <code>PeriodBoundaryRational</code></summary>

[Lean source](../PeriodBoundaryRational.lean) · [Supporting files](../PeriodBoundaryRational/)

[Theorem.lean](../PeriodBoundaryRational/Theorem.lean) gives `SharpPeriods.BoundaryRational.verified`. Consider a pair of complex schemes over a smooth base. Suppose its pullback to a proper surjective étale affine cover admits a [labeled moving normalization](#periodboundarycurves). Each fiber of the starting pair has one affine coordinate ring and topological identification, and the fibers of the normalization diagram give finite birational algebraic presentations in those coordinates. These are the geometric inputs `Site` and `Covered`. The original relative marking may be empty.

[periodboundarytrace](#periodboundarytrace) · [PeriodBoundaryRational/Sites](../PeriodBoundaryRational/Sites.lean) · [PeriodBoundaryRational/Comparison](../PeriodBoundaryRational/Comparison.lean) · [PeriodBoundaryRational/Pair](../PeriodBoundaryRational/Pair.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodboundaryrational)

</details>

<a name="periodboundaryunion"></a>

<details>
<summary>Descent of relative periods of reducible rational curves · <code>PeriodBoundaryUnion</code></summary>

[Lean source](../PeriodBoundaryUnion.lean) · [Supporting files](../PeriodBoundaryUnion/)

`SharpPeriods.BoundaryUnion.verified` applies to relative cohomology
in degree one. It uses a proper surjective étale cover of the smooth base.
On the cover the pair is a labeled pinching of moving punctured lines as
in [BoundaryComponents](#periodboundarycomponents). The
additional input `Covered` identifies the original fibers with affine
point spaces. Each component's polynomial map is finite and birational
onto its image. Their joint kernel consists of nilpotents.

[periodboundarycanonical](#periodboundarycanonical) · [periodboundarytrace](#periodboundarytrace) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodboundaryunion)

</details>

## Intrinsic Hodge and weight filtrations on curves

Start with [logarithmic periods of units](#periodboundarylogarithms). Pullbacks to marked punctured lines test the [intrinsic degree-one filtrations](#periodboundaryrelative). The [comparison on the scheme fiber](#periodboundaryfiberhodge) explains why the Deligne filtrations agree even when the fiber is nonreduced.

<a name="periodboundarylogarithms"></a>

<details>
<summary>Algebraic units on a smooth open curve · <code>PeriodBoundaryLogarithms</code></summary>

[Lean source](../PeriodBoundaryLogarithms.lean) · [Supporting files](../PeriodBoundaryLogarithms/)

For any regular unit on an affine algebraic curve and any smooth projective compactification, `period` integrates its logarithmic derivative on the ordinary Betti group relative to an arbitrary finite subset. The path integral is the increment of a continuous lift through the complex exponential. `realizes` proves equality on every representing relative singular chain.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodboundarylogarithms)

</details>

<a name="periodboundarycanonical"></a>

<details>
<summary>Intrinsic filtrations on reducible affine curves · <code>PeriodBoundaryCanonical</code></summary>

[Lean source](../PeriodBoundaryCanonical.lean) · [Supporting files](../PeriodBoundaryCanonical/) · `SharpPeriods.BoundaryCanonical.verified`

The construction takes place on degree-one relative singular cohomology with its integral Betti lattice. The definition of the two candidate steps uses only the complex affine coordinate ring and the relative marking.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodboundarycanonical)

</details>

<a name="periodboundaryrelative"></a>

<details>
<summary>Intrinsic filtrations with arbitrary affine markings · <code>PeriodBoundaryRelative</code></summary>

[Lean source](../PeriodBoundaryRelative.lean) · [Supporting files](../PeriodBoundaryRelative/)

`SharpPeriods.BoundaryRelative.verified` proves functoriality
of the relative degree-one mixed Tate structures under all
regular maps of pairs. It also proves existence and preservation
of both filtrations through a closed embedding covering the
unmarked locus, provided the source has the intrinsic structure.

[periodboundarycanonical](#periodboundarycanonical) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodboundaryrelative)

</details>

<a name="periodboundaryagreement"></a>

<details>
<summary>Transfer through an integral equivalence · <code>PeriodBoundaryAgreement</code></summary>

[Lean source](../PeriodBoundaryAgreement.lean) · [Supporting files](../PeriodBoundaryAgreement/)

The file [`PeriodBoundaryAgreement/Theorem.lean`](../PeriodBoundaryAgreement/Theorem.lean) compares two affine presentations over the same smooth base. A continuous family of maps of the relative pairs must induce isomorphisms on integral homology in degree one, and its restriction on every reduced complex fiber must come from an algebraic map. Each fiber must carry the intrinsic mixed structure of [`PeriodBoundaryRelative`](#periodboundaryrelative).

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodboundaryagreement)

</details>

<a name="periodboundarydeligne"></a>

<details>
<summary>Identification by morphisms of mixed Hodge structures · <code>PeriodBoundaryDeligne</code></summary>

[Lean source](../PeriodBoundaryDeligne.lean) · [Supporting files](../PeriodBoundaryDeligne/)

`SharpPeriods.BoundaryDeligne.verified` gives existence and uniqueness of the mixed structure on the degree-one Betti cohomology of a finite type affine complex pair whenever every irreducible component off the marking has rational function field in one variable. It also gives uniqueness for any algebraically closed marking whose two probe spaces satisfy `BoundaryRelative.Ready`.

[deligne](deligne.md#perioddelignelinehodge) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodboundarydeligne)

</details>

<a name="periodboundarycurvehodge"></a>

<details>
<summary>Identification with Deligne's mixed structures on affine curves · <code>PeriodBoundaryCurveHodge</code></summary>

[Lean source](../PeriodBoundaryCurveHodge.lean) · [Supporting files](../PeriodBoundaryCurveHodge/)

`Line` constructs a smooth projective compactification for each punctured line and compares its marked relative cohomology via the actual homeomorphism to the affine scheme. The periods of regular units span the explicit first Hodge step. The endpoint classes vanish under restriction to absolute cohomology. These inclusions prove that the inverse Betti comparison is a morphism of mixed structures. Strictness gives both inclusions in the forward direction and equality for every step, for every compactification.

[deligne](deligne.md#perioddelignecurves) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodboundarycurvehodge)

</details>

<a name="periodboundaryfiberhodge"></a>

<details>
<summary>Deligne comparison on the unreduced scheme fiber · <code>PeriodBoundaryFiberHodge</code></summary>

[Lean source](../PeriodBoundaryFiberHodge.lean) · [Supporting files](../PeriodBoundaryFiberHodge/)

`reduction` is a morphism from the spectrum of the algebra of functions on the reduced complex fiber to the original scheme-theoretic fiber. It is a closed immersion surjective on the underlying scheme points. The proof uses the constant-base relations, the identification on complex points and the Jacobson property. The two spaces have the same Krull dimension, and the inverse Betti comparison on the actual pair is exactly pullback by this morphism.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodboundaryfiberhodge)

</details>

<a name="periodboundarycartesian"></a>

<details>
<summary>Change of scheme presentation · <code>PeriodBoundaryCartesian</code></summary>

[Lean source](../PeriodBoundaryCartesian.lean) · [Supporting files](../PeriodBoundaryCartesian/)

For stable restrictions of a pair, `SharpPeriods.BoundaryCartesian.verified` compares iterated and single base change. In the Cartesian square the markings must agree on complex points. Transfer of intrinsic Deligne flags requires the fiber dimension bound in `BoundaryCurveSystem.Realizes`.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodboundarycartesian)

</details>

## Spreading a normalization over the base

The [normalization over the generic field](#periodboundaryparameter) uses a rational function field in one variable. Follow the [finite coefficient argument](#periodboundaryspreading) to obtain a family on an open, then the [stratification for reducible fibers](#periodboundaryspreadunion).

<a name="periodboundaryparameter"></a>

<details>
<summary>Rationality of the geometric generic fiber · <code>PeriodBoundaryParameter</code></summary>

[Lean source](../PeriodBoundaryParameter.lean) · [Supporting files](../PeriodBoundaryParameter/)

[Theorem.lean](../PeriodBoundaryParameter/Theorem.lean) gives `SharpPeriods.BoundaryParameter.verified`. Over an arbitrary algebraically closed field, an affine integral finite-type ring with rational function field has a finite birational normalization by a punctured affine line. This algebraic result applies to the reduction of the geometric generic fiber of a complex affine family. If the marking does not contain that entire fiber, there are algebraic data of the form used by [BoundaryAffine](#periodboundaryaffine). This includes the unit ideal, giving absolute cohomology.

[PeriodBoundaryParameter/Coordinate](../PeriodBoundaryParameter/Coordinate.lean) · [deligne](deligne.md#perioddelignerationalexistence) · [PeriodBoundaryParameter/Conductor](../PeriodBoundaryParameter/Conductor.lean) · [PeriodBoundaryParameter/Marking](../PeriodBoundaryParameter/Marking.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodboundaryparameter)

</details>

<a name="periodboundarybranches"></a>

<details>
<summary>Rational components of an affine fiber · <code>PeriodBoundaryBranches</code></summary>

[Lean source](../PeriodBoundaryBranches.lean) · [Supporting files](../PeriodBoundaryBranches/)

`SharpPeriods.BoundaryBranches.verified` supplies the simultaneous
algebraic normalization data over an algebraically closed geometric fiber.
`Good` requires that every minimal-prime quotient have fraction field a
rational function field in one variable over the ground field, and that the
given relative ideal be nonzero on each such component. This permits
singularities, intersections, and arbitrary nilpotent structure on the
original fiber.

[periodboundaryparameter](#periodboundaryparameter) · [periodboundaryatlas](#periodboundaryatlas) · [periodboundarylefschetz](#periodboundarylefschetz) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodboundarybranches)

</details>

<a name="periodboundaryaffine"></a>

<details>
<summary>An algebraic criterion for a family of rational curves · <code>PeriodBoundaryAffine</code></summary>

[Lean source](../PeriodBoundaryAffine.lean) · [Supporting files](../PeriodBoundaryAffine/)

[Theorem.lean](../PeriodBoundaryAffine/Theorem.lean) gives `SharpPeriods.BoundaryAffine.verified`. Start with an affine family `Spec R → Spec A` and the closed marking cut out by an ideal of `R`. Pull back to any smooth quasi-compact base `S`. On a proper surjective étale cover `Spec B → S`, give finite algebraic data for the normalization. The result `Ready` concerns the actual pair on `S`. It provides local products, graded-polarizable rational mixed filtrations in relative degree one, and both disc tests for every regular perverse realization. Its fiber filtrations agree with every intrinsic presentation of the reduced affine fiber.

[PeriodBoundaryAffine/Conditions](../PeriodBoundaryAffine/Conditions.lean) · [PeriodBoundaryAffine/Fiber](../PeriodBoundaryAffine/Fiber.lean) · [PeriodBoundaryAffine/Presentation](../PeriodBoundaryAffine/Presentation.lean) · [PeriodBoundaryAffine/Models](../PeriodBoundaryAffine/Models.lean) · [periodboundaryrational](#periodboundaryrational) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodboundaryaffine)

</details>

<a name="periodboundaryatlas"></a>

<details>
<summary>An algebraic certificate for simultaneous normalization · <code>PeriodBoundaryAtlas</code></summary>

[Lean source](../PeriodBoundaryAtlas.lean) · [Supporting files](../PeriodBoundaryAtlas/)

`SharpPeriods.BoundaryAtlas.verified` gives the intrinsic mixed
variation in relative degree one on a smooth base change of an affine
pair. The input includes a proper surjective étale cover on which the
normalization is described by the algebraic `Data`.

[periodboundaryunion](#periodboundaryunion) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodboundaryatlas)

</details>

<a name="periodboundaryspreading"></a>

<details>
<summary>Spreading the normalization and the markings · <code>PeriodBoundarySpreading</code></summary>

[Lean source](../PeriodBoundarySpreading.lean) · [Supporting files](../PeriodBoundarySpreading/)

[Theorem.lean](../PeriodBoundarySpreading/Theorem.lean) gives `SharpPeriods.BoundarySpreading.verified`. Given a complex affine family of finite type over a domain and [algebraic normalization data](#periodboundaryaffine) in a field extending the base ring, some **finite** set of coefficients suffices. Every base-flat subalgebra of that field containing those coefficients admits normalization data for the family. The original family need not be flat.

[PeriodBoundarySpreading/Basis](../PeriodBoundarySpreading/Basis.lean) · [PeriodBoundarySpreading/Line](../PeriodBoundarySpreading/Line.lean) · [PeriodBoundarySpreading/Morphism](../PeriodBoundarySpreading/Morphism.lean) · [PeriodBoundarySpreading/Conductor](../PeriodBoundarySpreading/Conductor.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodboundaryspreading)

</details>

<a name="periodboundarygeneric"></a>

<details>
<summary>Generic admissibility for rational affine curve families · <code>PeriodBoundaryGeneric</code></summary>

[Lean source](../PeriodBoundaryGeneric.lean) · [Supporting files](../PeriodBoundaryGeneric/)

For a finite type affine family over an integral complex base, assume the reduced geometric generic fiber is an integral rational curve and no marking contains that fiber. On one dense smooth principal open, [BoundaryGeneric.verified](../PeriodBoundaryGeneric/Theorem.lean) gives intrinsic admissible degree-one systems for the absolute family and finitely many closed markings.

[PeriodBoundaryGeneric/Cover](../PeriodBoundaryGeneric/Cover.lean) · [periodboundaryparameter](#periodboundaryparameter) · [periodboundaryspreading](#periodboundaryspreading) · [periodboundaryaffine](#periodboundaryaffine) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodboundarygeneric)

</details>

<a name="periodboundarylefschetz"></a>

<details>
<summary>Comparing geometric fibers with complex fibers · <code>PeriodBoundaryLefschetz</code></summary>

[Lean source](../PeriodBoundaryLefschetz.lean) · [Supporting files](../PeriodBoundaryLefschetz/)

For a morphism of finite type complex affine schemes and a geometric base point over an algebraically closed field $E$ of the same cardinality as $\mathbb C$, `BoundaryLefschetz.closed` identifies the reduced fiber with one over a complex point, semilinearly for an abstract field isomorphism $\mathbb C\simeq E$.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodboundarylefschetz)

</details>

<a name="periodboundarypoints"></a>

<details>
<summary>Mixed systems from rational complex fibers · <code>PeriodBoundaryPoints</code></summary>

[Lean source](../PeriodBoundaryPoints.lean) · [Supporting files](../PeriodBoundaryPoints/) · `SharpPeriods.BoundaryPoints.verified`

Let A → R describe an affine family of finite type over ℂ, with finitely many ideals of R specifying closed markings. Assume that at **every complex point** of the base the reduced fiber is integral, its function field is a rational function field in one variable over ℂ, and each marking is a proper subset of the fiber. Singularity of the curve and nilpotents in the family are allowed. These are all the geometric hypotheses of `Test`.

[periodboundarylefschetz](#periodboundarylefschetz) · [periodboundarystrata](#periodboundarystrata) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodboundarypoints)

</details>

<a name="periodboundarystrata"></a>

<details>
<summary>Simultaneous smooth strata for rational affine curve families · <code>PeriodBoundaryStrata</code></summary>

[Lean source](../PeriodBoundaryStrata.lean) · [Supporting files](../PeriodBoundaryStrata/) · `SharpPeriods.BoundaryStrata.verified`

`stratify` partitions the spectrum of a finite-type complex algebra into finitely many smooth affine locally closed strata with the frontier condition. On each stratum `Works` gives the full conclusion of `BoundaryAffine.Ready` for the absolute curve family and each of the specified relative markings. In particular the systems in degree one have rational graded-polarizable admissible flags that agree with the intrinsic fiber construction. The family may be singular and nonreduced. The input `Tests` requires integral rational reduction and proper markings after passage to each algebraically closed generic field of an integral finite-type test base.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodboundarystrata)

</details>

<a name="periodboundaryspreadunion"></a>

<details>
<summary>Admissibility for families of reducible rational curves · <code>PeriodBoundarySpreadUnion</code></summary>

[Lean source](../PeriodBoundarySpreadUnion.lean) · [Supporting files](../PeriodBoundarySpreadUnion/)

`SharpPeriods.BoundarySpreadUnion.verified` gives a finite
smooth affine frontier stratification of the base. On each stratum
it constructs the graded-polarizable mixed variation of **actual
relative singular cohomology in degree one**, with both
meromorphic-disc conditions. The filtrations agree on every fiber
with the intrinsic ones from
[BoundaryCanonical](#periodboundarycanonical).

[periodboundaryatlas](#periodboundaryatlas) · [periodboundarybranches](#periodboundarybranches) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodboundaryspreadunion)

</details>

## Marked components and isolated points

[Excision](#periodboundarydeleting) removes components contained in the marking. [Adding isolated points](#periodboundaryisolated) to the marking preserves positive-degree integral relative homology but can change degree zero. The [generic component criterion](#periodboundaryrationalopen) allows points and rational curves off the marking.

<a name="periodboundarysupport"></a>

<details>
<summary>Removing components contained in a marking · <code>PeriodBoundarySupport</code></summary>

[Lean source](../PeriodBoundarySupport.lean) · [Supporting files](../PeriodBoundarySupport/)

For an affine algebra and relative ideal `V`, `support V` is the
quotient by the intersection of the minimal primes **not**
containing `V`. Its reduced closed locus is the closure of the
unmarked part. This construction can be made over the generic
base itself without choosing or ordering geometric components.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodboundarysupport)

</details>

<a name="periodboundarydeleting"></a>

<details>
<summary>Deleting wholly marked components in a family · <code>PeriodBoundaryDeleting</code></summary>

[Lean source](../PeriodBoundaryDeleting.lean) · [Supporting files](../PeriodBoundaryDeleting/)

`SharpPeriods.BoundaryDeleting.verified : Claims` reduces the
relative degree-one problem to a family on the surviving support
from [BoundarySupport](#periodboundarysupport).

* `Immersion` constructs a **closed immersion** on the actual
  scheme pullback over the smooth base. It respects projections.
  The marking is exactly the inverse image, and points outside
  the marking have a unique preimage.
* `Theorem` applies
  [BoundaryExcision](#periodboundaryexcision)
  to a homologically stable original pair. Given
  [BoundaryAtlas.Ready](#periodboundaryatlas)
  on the surviving family, it transfers the graded-polarizable
  variation and both disc conditions. `Computed` specifies the
  two filtrations via the inverse of the pullback on cohomology
  and the intrinsic filtrations on each surviving fiber.

The surviving family only needs to admit a mixed rational-curve
description on the base in question. Components contained in the
marking can have arbitrary dimension.

</details>

<a name="periodboundaryoff"></a>

<details>
<summary>Admissibility from rationality off the relative marking · <code>PeriodBoundaryOff</code></summary>

[Lean source](../PeriodBoundaryOff.lean) · [Supporting files](../PeriodBoundaryOff/)

`SharpPeriods.BoundaryOff.verified` gives a common finite
smooth affine frontier stratification for any finite list of
finite-type complex affine families of closed pairs pulled back to
a common finite-type base. It needs the rational function field
test on complex fibers **in the image of the specified parameter
map**. The test only applies to components meeting the complement
of the marking. Components contained entirely in the marking may be
arbitrary. The other components must have function field
isomorphic to the rational function field in one variable.

[periodboundarydeleting](#periodboundarydeleting) · [periodboundaryatlas](#periodboundaryatlas) · [periodboundarysupport](#periodboundarysupport) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodboundaryoff)

</details>

<a name="periodboundaryintrinsic"></a>

<details>
<summary>Admissibility on the original affine pair · <code>PeriodBoundaryIntrinsic</code></summary>

[Lean source](../PeriodBoundaryIntrinsic.lean) · [Supporting files](../PeriodBoundaryIntrinsic/)

`SharpPeriods.BoundaryIntrinsic.verified` gives simultaneous smooth affine strata satisfying the frontier condition. In `many` the base may be a quasi-compact scheme locally of finite type over the complex numbers. There are finitely many families, each obtained by a specified map from that base to an affine family.

[periodboundaryrelative](#periodboundaryrelative) · [periodboundaryoff](#periodboundaryoff) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodboundaryintrinsic)

</details>

<a name="periodboundaryisolated"></a>

<details>
<summary>Isolated points in a relative subset · <code>PeriodBoundaryIsolated</code></summary>

[Lean source](../PeriodBoundaryIsolated.lean) · [Supporting files](../PeriodBoundaryIsolated/)

`SharpPeriods.BoundaryIsolated.verified` proves that adding finitely many isolated points to any closed marking induces an isomorphism on integral relative homology in all positive degrees. It also identifies the two intrinsic mixed flags in degree one on finite-type affine complex pairs, whenever the enlarged pair has the probe splitting.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodboundaryisolated)

</details>

<a name="periodboundarypointbranches"></a>

<details>
<summary>The geometric component test with isolated points · <code>PeriodBoundaryPointBranches</code></summary>

[Lean source](../PeriodBoundaryPointBranches.lean) · [Supporting files](../PeriodBoundaryPointBranches/)

`SharpPeriods.BoundaryPointBranches.verified` allows a surviving component to be a point or have rational function field in one variable. On a finite-type affine complex scheme this is tested by maximality of the minimal prime or an isomorphism of its fraction field with `RatFunc ℂ`.

[periodboundarybranches](#periodboundarybranches) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodboundarypointbranches)

</details>

<a name="periodboundarypointlocus"></a>

<details>
<summary>Separating the added point components · <code>PeriodBoundaryPointLocus</code></summary>

[Lean source](../PeriodBoundaryPointLocus.lean) · [Supporting files](../PeriodBoundaryPointLocus/)

`SharpPeriods.BoundaryPointLocus.verified` gives a common principal open of an integral affine base, independent of the choice of marking. In every reduced complex fiber over this open, the auxiliary closed locus of [`PeriodBoundaryPointBranches`](#periodboundarypointbranches) is finite and open. Adding it to any marking adds only finitely many isolated points.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodboundarypointlocus)

</details>

<a name="periodboundaryrebase"></a>

<details>
<summary>Changing the affine base and the relative subset · <code>PeriodBoundaryRebase</code></summary>

[Lean source](../PeriodBoundaryRebase.lean) · [Supporting files](../PeriodBoundaryRebase/)

`Marks` removes finitely many isolated points from an enlarged marking in a stable family. The geometric map is the identity on the ambient space. In degree one the integral map is invertible by [`PeriodBoundaryIsolated`](#periodboundaryisolated). The reduced fiber comparisons commute with this map, so both intrinsic filtrations survive the change.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodboundaryrebase)

</details>

<a name="periodboundarypointspread"></a>

<details>
<summary>Generic affine pairs of rational curves · <code>PeriodBoundaryPointSpread</code></summary>

[Lean source](../PeriodBoundaryPointSpread.lean) · [Supporting files](../PeriodBoundaryPointSpread/)

`A` and `R` are finite type complex algebras, with a fixed morphism `Spec R → Spec A` and a closed marking cut out by `I`. `C` is an integral affine test base mapping to `Spec A`. `Generic` is a condition on the base change of `R` to an algebraic closure of the fraction field of `C`. Each irreducible component meeting the complement of the marking must be a point or have rational function field in one variable. Entirely marked components are unrestricted.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodboundarypointspread)

</details>

<a name="periodboundaryrationalopen"></a>

<details>
<summary>Geometric generic rational components · <code>PeriodBoundaryRationalOpen</code></summary>

[Lean source](../PeriodBoundaryRationalOpen.lean) · [Supporting files](../PeriodBoundaryRationalOpen/)

`SharpPeriods.BoundaryRationalOpen.verified` proves that having rational curve or point components outside the marking on the geometric generic fiber is equivalent to the same property on all complex fibers over some nonempty principal open.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodboundaryrationalopen)

</details>

<a name="periodboundaryrationalcurves"></a>

<details>
<summary>Admissible mixed systems of affine rational curves · <code>PeriodBoundaryRationalCurves</code></summary>

[Lean source](../PeriodBoundaryRationalCurves.lean) · [Supporting files](../PeriodBoundaryRationalCurves/)

For the affine family, each reduced fiber component meeting the complement of a marking must be a point or have rational function field in one variable. `SharpPeriods.BoundaryRationalCurves.verified` constructs graded-polarized admissible systems by stratification. The test is needed only on fibers reached by the parameter maps.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodboundaryrationalcurves)

</details>

## Stratified families and their limits

Check the [scheme-fiber hypothesis](#periodboundarychartmodel) before using the [limit theorem](#periodboundarycurvelimits). The entire fiber has dimension at most one, and components meeting the unmarked locus must be points or rational curves. The limit on a stratum need not describe the cohomology of a degenerate fiber in another stratum.

<a name="periodboundarydimension"></a>

<details>
<summary>Generic dimension and actual scheme fibers · <code>PeriodBoundaryDimension</code></summary>

[Lean source](../PeriodBoundaryDimension.lean) · [Supporting files](../PeriodBoundaryDimension/)

`SharpPeriods.BoundaryDimension.verified` relates Krull dimension of the geometric generic affine algebra to dimension of the complex scheme fibers, over a finite type integral affine base.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodboundarydimension)

</details>

<a name="periodboundarychartmodel"></a>

<details>
<summary>Intrinsic test for a relative rational curve · <code>PeriodBoundaryChartModel</code></summary>

[Lean source](../PeriodBoundaryChartModel.lean) · [Supporting files](../PeriodBoundaryChartModel/)

`SharpPeriods.BoundaryChartModel.verified` gives an affine model after every affine base change of an affine family morphism. The marking is the actual inverse image on complex points.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodboundarychartmodel)

</details>

<a name="periodboundaryvanish"></a>

<details>
<summary>Higher cohomology of the surviving rational curves · <code>PeriodBoundaryVanish</code></summary>

[Lean source](../PeriodBoundaryVanish.lean) · [Supporting files](../PeriodBoundaryVanish/)

`SharpPeriods.BoundaryVanish.verified` proves that complex relative cohomology in degrees at least two vanishes for the affine pairs of [`PeriodBoundaryIntrinsic`](#periodboundaryintrinsic). It applies both to an individual pair and to the actual topological pair in each scheme fiber satisfying `BoundaryOff.At`.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodboundaryvanish)

</details>

<a name="periodboundarydegrees"></a>

<details>
<summary>Simultaneous results in every degree · <code>PeriodBoundaryDegrees</code></summary>

[Lean source](../PeriodBoundaryDegrees.lean) · [Supporting files](../PeriodBoundaryDegrees/)

`SharpPeriods.BoundaryDegrees.verified` constructs one smooth affine stratification with the frontier condition for finitely many affine families on a common quasi-compact base locally of finite type over the complex numbers. The hypothesis concerns only the irreducible components of reduced complex fibers meeting the complement of a marking. Their function fields must be rational in one variable. One may include the empty marking to study absolute cohomology.

[periodboundaryintrinsic](#periodboundaryintrinsic) · [periodboundaryvanish](#periodboundaryvanish) · [deligne](deligne.md#perioddelignedegreezero) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodboundarydegrees)

</details>

<a name="periodboundarycurvesystem"></a>

<details>
<summary>Admissible variations realizing Deligne's filtrations on the scheme fibers · <code>PeriodBoundaryCurveSystem</code></summary>

[Lean source](../PeriodBoundaryCurveSystem.lean) · [Supporting files](../PeriodBoundaryCurveSystem/)

`SharpPeriods.BoundaryCurveSystem.verified` applies to families of relative affine curves, with no choices of Hodge flags as input to its construction. `affine` assumes only that each irreducible component of each reduced complex fiber is a point or a rational curve. It permits arbitrary closed markings, singularities, disconnected fibers, empty pairs and nonreduced scheme structure. `joint` permits distinct affine parameter maps on a common base. In this version every reached fiber has dimension at most one and the curve components inside its marking can have arbitrary genus.

[deligne](deligne.md#perioddelignecurves) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodboundarycurvesystem)

</details>

<a name="periodboundaryrecognition"></a>

<details>
<summary>Admissibility of a given smooth realization from its ordinary fibers · <code>PeriodBoundaryRecognition</code></summary>

[Lean source](../PeriodBoundaryRecognition.lean) · [Supporting files](../PeriodBoundaryRecognition/)

`SharpPeriods.BoundaryRecognition.verified` applies to a smooth mixed system on any smooth algebraic base. The required link identifies its Betti system integrally with relative degree-one cohomology of a specified affine family pulled back by a map of bases. It can be the canonical link of a stable pullback.

[periodboundaryintrinsic](#periodboundaryintrinsic) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodboundaryrecognition)

</details>

<a name="periodboundarygenericsystem"></a>

<details>
<summary>Generic construction of admissible Deligne variations · <code>PeriodBoundaryGenericSystem</code></summary>

[Lean source](../PeriodBoundaryGenericSystem.lean) · [Supporting files](../PeriodBoundaryGenericSystem/)

`SharpPeriods.BoundaryGenericSystem.verified` applies to an affine family morphism of complex schemes, a closed marking and a morphism to its base from an integral affine scheme of finite type.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodboundarygenericsystem)

</details>

<a name="periodboundarygeometricsystem"></a>

<details>
<summary>Admissible variations for relative affine rational curves · <code>PeriodBoundaryGeometricSystem</code></summary>

[Lean source](../PeriodBoundaryGeometricSystem.lean) · [Supporting files](../PeriodBoundaryGeometricSystem/)

`SharpPeriods.BoundaryGeometricSystem.verified` constructs the mixed systems for actual families of schemes. Each family morphism is affine. Its source is of finite type over the complex numbers, its target is locally of finite type and the marking is a closed immersion. The simultaneous parameter space may be nonaffine and may map to different targets. The test is imposed only at the complex points reached by these maps.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodboundarygeometricsystem)

</details>

<a name="periodboundarycurvelimits"></a>

<details>
<summary>Nearby mixed Hodge structures for relative affine rational curves · <code>PeriodBoundaryCurveLimits</code></summary>

[Lean source](../PeriodBoundaryCurveLimits.lean) · [Supporting files](../PeriodBoundaryCurveLimits/)

`SharpPeriods.BoundaryCurveLimits.verified` concerns an affine family morphism with source of finite type over the complex numbers and a closed marking. The test on a fiber requires dimension at most one. Every irreducible component meeting the complement of the marking must be a point or have a rational function field in one variable. Components contained in the marking may have positive genus.

[periodboundarycurves](#periodboundarycurves) · [periodboundarysplitting](#periodboundarysplitting) · [periodboundarytrace](#periodboundarytrace) · [periodboundarypointspread](#periodboundarypointspread) · [periodboundarycurvehodge](#periodboundarycurvehodge) · [periodboundarygeometricsystem](#periodboundarygeometricsystem) · [periodboundarygenericsystem](#periodboundarygenericsystem) · [periodboundarytransport](#periodboundarytransport) · [periodboundarydiagonal](#periodboundarydiagonal) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/boundary.md#periodboundarycurvelimits)

</details>
