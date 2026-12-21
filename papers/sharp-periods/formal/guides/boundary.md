# Specialization and boundary tests

[Guides by topic](../README.md#guides-by-topic) · [Module index](modules.md) · [Proof of Theorem 1.1](../../../../docs/SharpPeriods.md)

For a flat algebraic connection on a smooth base, start with [graph specialization](#periodspecializationsheaf) to construct the rational Kashiwara–Malgrange filtration along a regular function. For a variation with given Hodge and weight filtrations, start with [Saito’s two disc tests](#periodboundarymixed) to decide admissibility. The existence of the graph filtration alone does not settle either test.

For [affine families of curves](#periodboundarycurvelimits), both tests hold after stratification if every component meeting the unmarked locus is a point or a rational curve. Its proof runs from moving punctured lines through descent and stratification to the limiting mixed structure.

## Topics

Choose a topic, then expand a note for the hypotheses, results and Lean files.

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

**Proof**

- `Joint` proves that the homogeneous Euler and box equations have
  only the zero solution over any field extension in which the
  coefficient variables are algebraically independent. A nonzero
  solution gives a nonzero vertex of the degree simplex. Normalize
  this slot to one. The exchanges recover all entries from vertex
  slots and immediate neighbors. The Euler equations recover the
  corresponding coefficient variables from the other coefficients
  and the normalized solution. This contradicts independence because
  the vertex slot no longer needs a generator.
- `Symbol` uses the fraction fields of prime quotients to put each
  variable in the radical of the characteristic ideal. A finite set
  of coefficients suffices to specialize the power identities into
  any commutative ring.
- `Weyl` proves the falling factorial identity
  `(X*T)^p - X*T = X^p*T^p` when `T*X = X*T + 1` and `p = 0`.
  `Annihilator` applies the symbol identities to commuting derivative
  powers and Frobenius multipliers, modulo the annihilator of a
  single row. `Reduction` works on the additive quotient by multiples
  of the prime.
- `Model` places a finite set of rational functions in a finitely
  generated differential subring. `Frame` restricts the covariant
  operators to its rows. `GKZ` transports denominator-cleared real
  polynomial identities into the complex function field.

The set of coefficients for the power identities and the exponents
are existential. This argument gives no numerical bound for their
size. It handles coordinate derivatives. Transfer to marked chart
directions and regularity at the divisor are separate tasks.

</details>

<a name="periodmixed"></a>

<details>
<summary>Period branches of mixed geometric origin · <code>PeriodMixed</code></summary>

[Lean source](../PeriodMixed.lean) · [Supporting files](../PeriodMixed/)

`SharpPeriods.Mixed.verified : Claims` proves arithmetic nilpotence
in every frame of a differential module built from projective
connecting maps and constant modules. The ground field is a
finite extension of $\mathbb C(t_1,\ldots,t_n)$ with derivations
extending the coordinate derivatives. The supporting ring
can depend on the frame. On a finite atlas of semialgebraic
patches with étale coordinates, the theorem gives definability
of transported period graphs for these modules.

- `Lattice` extends prime divisibility from basis vectors to all vectors of a supporting lattice, uniformly for all sufficiently large primes.
- `Extension` works with two horizontal maps. The only condition on them is containment of the kernel of the second in the image of the first. This allows a segment of a long exact sequence.
- `Pair` and `Product` prove nilpotence for the target of a horizontal bilinear map with spanning image, and for one factor of a horizontal pairing that separates its vectors.
- `Origin` defines the class generated by constants and smooth or logarithmic projective diagrams under those operations and differential subquotients.
- `Operations` constructs the connections on tensor products, spaces of linear maps, duals, direct sums, invariant subspaces and quotients of invariant subspaces.
- `Theorem` specializes these results to rational chart equations and transported pairings. `System.branch` places the graphs among the permitted generators of `General.intermediate`.

**Scope**

The geometric constructions take place over a common algebraic function field. Their inputs do not include assumptions about singularities at infinity or monodromy. The proof deals with explicit constructions of flat modules. It does not prove that arbitrary singular algebraic pairs or mixed Hodge modules admit those constructions, or that a given pairing is transported by the resulting flat connection.

</details>

<a name="periodkatz"></a>

<details>
<summary>From nilpotent curvature to logarithmic period charts · <code>PeriodKatz</code></summary>

[Lean source](../PeriodKatz.lean) · [Supporting files](../PeriodKatz/)

Import `PeriodKatz`. The hypotheses are a nonzero polynomial denominator, a flat rational system on its principal open, and an arithmetic model of coordinate curvature nilpotence as defined in `PeriodGeometry.NilModel`.

**Main theorems**

All names below are in `SharpPeriods`.

- `AlgebraicChart.Affine.Disc.Projection.fuchs_bound` produces a transverse scalar equation for each standard row. Its order is at most the rank and its indicial roots are rational.
- `AlgebraicChart.Affine.Model.quasi_of_nil` proves quasi-unipotence of the actual transverse monodromy on every locally dominant rational model mapping into the principal open. `circles_of_nil` supplies the circle criterion used in chart estimates.
- `Alteration.Projective.Window.dominates` verifies local dominance for the projective windows. `AlgebraicChart.Affine.Dominant.cut` preserves it on open restrictions.
- `Horizontal.Principal.cover_of_nil` supplies logarithmic charts covering the whole principal open. `Horizontal.Principal.graph_of_nil` bounds the graph of a rational pairing with any real horizontal section pulled back along an input map. The scale is uniform for fixed system and input bounds. Its existence here is qualitative.

**Arithmetic proof**

`NilPull`, `Periodic` and `NilChart` transport the curvature from the affine coordinates to a transverse Euler derivation on a smooth chart. The characteristic-`p` scalar derivation equals its own `p`th iterate. The differential subrings used in reduction are finitely generated over the integers.

`CompanionSpread` transports nilpotence through a cyclic row equation. `PuncturedModel` contracts divisibility by large primes from the localization off the marked parameter. `Slope` and `NoSlope` rule out a positive pole slope by tracking the leading terms of the iterated companion operator.

`ResidualPacket` specializes the residue equation and proves that Frobenius fixes its eigenvalues in every sufficiently large prime characteristic. `PeriodSplit.Rational` supplies the rationality criterion. `NilRegular` converts the split residue polynomial into a bounded-order Fuchs relation. `DominantAction` and `Theorem` connect these relations to the analytic charts and graph theorem.

The construction of arithmetic models for the volume system is in `PeriodNil.GKZ`.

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

* An [interval of a filtration](../PeriodNearby/Filtration.lean) has a finite full
  initial lattice, stable intermediate pieces, and a last piece
  contained in the parameter times the first. On each successive
  quotient the Euler operator minus a rational exponent is nilpotent.
  Composition gives an annihilator of the residue.
* [Subobjects and quotients](../PeriodNearby/Morphisms.lean) inherit regularity and
  rational exponents. For an [extension](../PeriodNearby/Extension.lean) the proof
  lifts generators of the quotient lattice, clears the errors and
  relations by a single power of the parameter, and constructs a
  lattice in the middle term. The exponents of the lifted part
  shift by that power.
* [Ramified descent](../PeriodNearby/Valued.lean) works even when the extension of
  discrete valuation rings is infinite. The comparison intertwines
  Euler operators with scale $1/e$ and has a linear left inverse
  after scalar extension. The residual factors downstairs have
  exponents $(q+j)/e$ for $0\le j\lt e$. The proof descends finite
  generation by reflecting integrality and clearing a common
  denominator upstairs.

The theorem allows every semialgebraic branch restriction, including
cuts inside the exceptional locus of the generic basis. It requires
path independence only for the specified evaluation. The resulting
graphs belong to the analytic structure. The proof does not construct
the nearby-cycle filtration of a general mixed Hodge module.

</details>

<a name="periodspecializationcenter"></a>

<details>
<summary>Conic relations modulo primes · <code>PeriodSpecializationCenter</code></summary>

[Lean source](../PeriodSpecializationCenter.lean) · [Supporting files](../PeriodSpecializationCenter/)

`SharpPeriods.SpecializationCenter.verified : Claims` describes
the arithmetic test used for algebraic direct images. Let P be a
Weyl module over a field K in n variables.

* A `Model` is a submodule over a finitely generated subring of K.
  It is stable under the Weyl operators and generated by finitely
  many vectors under their action.
* An expression `s` represents a polynomial in the 2n position
  and momentum variables. `s.op` replaces every coefficient and
  every generator by its p-th power. Composition follows the
  specified order in the expression.
* `Vanishes` requires for **each fixed input vector** one model
  containing the quotients by p of the resulting vectors for
  every sufficiently large prime. The model may depend on the
  input vector and the expression. `Criterion` requires a nonzero
  homogeneous dependence for any n+1 phase coordinates. The
  weight of a momentum is one and the weight of a position is zero.

`Reduction` constructs the operator algebra on a model modulo p.
The p-th powers commute there. Frobenius on the scalar subring
and evaluation at the commuting powers give a ring homomorphism.
Thus `Vanishes.congr` and `mem_ideal` identify a genuine ideal
of polynomial relations. `Criterion.single` places one nonzero
polynomial in the positions times a power of the chosen momentum
in this ideal.

The criterion is an arithmetic sufficient condition. It does not
stipulate regularity or rational specializability. See
[the projection theorem](#periodspecializationpush)
for its behavior under integration and restriction.

</details>

<a name="periodspecializationoperators"></a>

<details>
<summary>Integral Noetherianity for differential operators · <code>PeriodSpecializationOperators</code></summary>

[Lean source](../PeriodSpecializationOperators.lean) · [Supporting files](../PeriodSpecializationOperators/)

`SharpPeriods.SpecializationOperators.verified : Claims` works
over a Noetherian commutative coefficient ring and a finite set
of linear operators whose pairwise commutators are scalars.

* `finite` proves every stable submodule of a finitely generated
  differential module is finitely generated under the operators.
  Adjoin one operator at a time. `Noetherian.grid` stabilizes the
  leading coefficient modules of an increasing chain simultaneously
  in all degrees.
* `Noetherian.prime_free` saturates a submodule by factorials.
  This ascending chain stabilizes. Bézout cancellation then shows
  the quotient has no p-torsion for any sufficiently large prime.
* `Noetherian.uniform` gives one finite exceptional set for
  all quotients by an increasing chain of stable submodules.
* `model` and `submodel` apply these facts to the
  [integral Weyl models](#periodspecializationcenter).

No freeness over the arithmetic coefficient ring is required.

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

`SharpPeriods.SpecializationTails.verified : Claims` handles a
Weyl pair X, D commuting with finitely many horizontal operators.
Work over a Noetherian ring. Let B be generated under the horizontal
operators and the Euler operator XD. For an integer j, the shift
is the j-th power of X if j is nonnegative and the (−j)-th power
of D otherwise. The filtration V up to degree k is the sum of the
shifted copies of B for j at most k.

1. The kernels in B of the maps to the graded pieces form two
   increasing chains, one in each direction starting at zero.
   Both stabilize by [integral Noetherianity](#periodspecializationoperators).
2. `Pair.pure` proves simultaneous p-saturation of every filtration
   step in their union for all sufficiently large primes.
   `Pair.extract` then reads off an extremal coefficient from a
   sum divisible by p.
3. `Pair.disjoint` uses the Weyl commutator to separate graded
   vectors killed by both bounded powers. The required bound on p
   depends only on the two stabilization indices.
4. `Pair.intersection` and `Pair.project` conclude divisibility
   modulo the range of D, with the quotient by p represented in B.

This is an integral weight filtration. The proof does not require
a rational Kashiwara–Malgrange filtration or separation of V at
negative infinity.

</details>

<a name="periodspecializationpush"></a>

<details>
<summary>Arithmeticity of coordinate integration and restriction · <code>PeriodSpecializationPush</code></summary>

[Lean source](../PeriodSpecializationPush.lean) · [Supporting files](../PeriodSpecializationPush/)

`SharpPeriods.SpecializationPush.verified : Claims` proves the
[conic Frobenius criterion](#periodspecializationcenter)
for both cohomology groups of the two-term complex defined by
one coordinate derivative, and also for both groups when the map
is multiplication by that coordinate. The coefficient field has
characteristic zero. The input module need not be holonomic.

* `relation` expands a homogeneous relation in one additional
  generator. Each horizontal coefficient on its support is
  nonzero and homogeneous.
* `Axis.divisible` multiplies the coefficient at the greatest
  positive-axis power by the coefficient at the least negative-axis
  power. These give the two tests in the
  [integral weight filtration](#periodspecializationtails).
  One finite model contains both sets of prime-divisibility witnesses.
* `Axis.output` and `Axis.push` pass the degree-zero witness through
  a horizontal surjection killing the relative differential. Euler
  acts as minus the identity after projection, so the witness lies
  in a finitely generated horizontal model.
* `Axis.injective` proves uniqueness of polynomial expansions in
  the complementary coordinate on the kernel. `Axis.capture`
  bounds all their coefficients inside a horizontal model by
  intersecting the ambient integral model with the polynomial
  submodule. `Axis.sub` then reads off any one nonzero coefficient.
* `kernel`, `cokernel`, `restrict_ker` and `restrict_coker` use
  the actual horizontal Weyl actions on the two kernels and quotients.

The criterion is proved separately for each fixed section, with a
model independent of p. The proof avoids any base-change assumption
on integral relative de Rham cohomology. It concerns the algebraic
operators and does not identify topological period pairings.

</details>

<a name="periodspecializationimage"></a>

<details>
<summary>Arithmeticity of relative affine de Rham cohomology · <code>PeriodSpecializationImage</code></summary>

[Lean source](../PeriodSpecializationImage.lean) · [Supporting files](../PeriodSpecializationImage/)

`SharpPeriods.SpecializationImage.verified : Claims` proves
preservation of the [conic Frobenius criterion](#periodspecializationcenter)
under a segment of a horizontal exact sequence and under any
number of relative coordinate integrations.

* `forward` and `backward` transfer all sections in a fixed
  arithmetic model along an intertwining linear map. The backward
  statement works on the intersection with the image, using
  integral Noetherianity. `quotient` and `submodule` give the
  resulting inheritance laws in characteristic zero.
* `uniform` puts the witnesses for every section in a fixed
  differential model into a single larger model, simultaneously for
  every sufficiently large prime. The proof uses centrality of
  Frobenius powers and generation by finitely many sections.
* `extension` multiplies annihilators of the two outside modules
  when the kernel of the second arrow lies in the image of the
  first. No splitting or integral exactness is required.
* `projection` uses the [two-term theorem](#periodspecializationpush)
  and the exact sequence of the mapping cone. `direct` iterates
  for every number of relative variables of an arbitrary square-zero
  Weyl-linear complex. `direct_terms` starts with the terms of the
  complex and `deRham` starts with an individual Weyl module.

The conclusion concerns the differential module on cohomology.
The identification of a geometric complex with this one and the
comparison with a topological pairing are separate tasks.

</details>

## Rational exponents and the canonical filtration

Trace the argument from [Euler eigenvalues](#periodspecializationeuler) to a Bernstein polynomial and then the [rational filtration](#periodspecializationcanonical). The existence theorem here assumes holonomicity and the arithmetic criterion over an uncountable algebraically closed field of characteristic zero.

<a name="periodspecializationkummer"></a>

<details>
<summary>Euler eigenvalues in one variable · <code>PeriodSpecializationKummer</code></summary>

[Lean source](../PeriodSpecializationKummer.lean) · [Supporting files](../PeriodSpecializationKummer/)

`SharpPeriods.SpecializationKummer.verified : Claims` gives a
rational Euler eigenvalue for every eigenvector of a Weyl module
on the affine line satisfying the
[conic Frobenius criterion](#periodspecializationcenter).
The coefficient field can be any field of characteristic zero.

If the eigenvalue is not integral, the positive multiplication
powers and the negative differentiation powers of an eigenvector
give a linearly independent family. The Weyl commutator computes
the actions on this family and shows that its integral span is
stable over any coefficient ring containing the eigenvalue.

`capture` places the intersection with any fixed model in such
an integral span over a finitely generated ring. `divisible`
uses the homogeneous single-coordinate relation, cancellation
of equal multiplication and differentiation powers, and one
nonzero polynomial coefficient. It shows that a falling factorial
of the eigenvalue is divisible by p in this one ring for every
sufficiently large prime. Its order is allowed to depend on p.

In each residual field the eigenvalue is therefore the image of
an integer. `fixed` applies the
[Frobenius rationality theorem](periods.md#periodsplit).

</details>

<a name="periodspecializationeuler"></a>

<details>
<summary>Rational Euler spectra in arbitrary dimension · <code>PeriodSpecializationEuler</code></summary>

[Lean source](../PeriodSpecializationEuler.lean) · [Supporting files](../PeriodSpecializationEuler/)

`SpecializationEuler.rational` applies to a Weyl module over an uncountable algebraically closed field of characteristic zero. It needs the arithmetic criterion and an exhaustion by countably many finite-dimensional spaces. Every eigenvalue of every coordinate Euler operator is then rational.

* `Coordinates` transports the arithmetic criterion through permutations and translations.
* `Block` isolates the submodule with irrational generalized spectrum. Its stability uses the integral shifts of the Euler operator under normal multiplication and differentiation.
* `Theorem` cuts a transverse coordinate by a scalar chosen by the resolvent argument in `SpecializationDixmier`. Both the kernel and cokernel inherit the arithmetic criterion and the irrational block. On the last line `SpecializationKummer.rational` excludes that block.

The theorem constrains actual eigenvalues. Existence of an annihilating polynomial for an Euler operator on a graded module requires additional arguments. The closed statement is `SpecializationEuler.verified`.

</details>

<a name="periodspecializationdixmier"></a>

<details>
<summary>Resolvents and algebraicity on holonomic modules · <code>PeriodSpecializationDixmier</code></summary>

[Lean source](../PeriodSpecializationDixmier.lean) · [Supporting files](../PeriodSpecializationDixmier/)

`SharpPeriods.SpecializationDixmier.verified : Claims` works
over an uncountable algebraically closed field.

* `spectrum` concerns an arbitrary linear operator on a nonzero
  space exhausted by countably many finite-dimensional subspaces.
  Some scalar translate of the operator has a nonzero kernel or
  a nonzero cokernel. The proof bounds the set of possible
  resolvents of a fixed nonzero vector in each finite-dimensional
  step by a finite set of eigenvalues.
* `annihilator` applies in characteristic zero to an endomorphism
  commuting with the Weyl action on a holonomic module. Finite
  length makes an injective endomorphism surjective. Apply the
  spectrum result on the successive nonzero images of products
  of scalar translates. Each new root strictly enlarges the
  kernel, giving a split annihilator whose roots are eigenvalues.

This argument is purely algebraic. It requires no choice of
topology on the Weyl module.

</details>

<a name="periodspecializationgraded"></a>

<details>
<summary>Bernstein polynomials on the associated graded module · <code>PeriodSpecializationGraded</code></summary>

[Lean source](../PeriodSpecializationGraded.lean) · [Supporting files](../PeriodSpecializationGraded/)

`SharpPeriods.SpecializationGraded.verified` is the closed certificate. An integer filtration is increasing. Multiplying by the normal coordinate lowers the index by one and normal differentiation raises it by one. Tangential Weyl operators preserve it.

* `Filtration` constructs the Weyl action on the direct sum of successive quotients. The map `mark j` agrees with the quotient map on the filtered subspace of index `j`.
* `Growth` compares the Bernstein growth of each finitely generated piece of the associated graded module with a growth estimate upstairs. This gives holonomicity without imposing any finiteness or exhaustion condition on the filtration.
* `Euler` constructs the grading operator. Adding it to the normal Euler operator gives an endomorphism commuting with all Weyl generators.
* `Theorem` uses the finite-length and scalar endomorphism results to produce one split annihilating polynomial. On grade `j` its argument is the normal Euler operator plus `j`. If the graded module satisfies the arithmetic Frobenius criterion, all roots may be chosen rational.

The last implication uses an arithmetic hypothesis on the **associated graded module**. The existence statement for a split polynomial has no arithmetic hypothesis. Both apply over uncountable algebraically closed fields of characteristic zero.

</details>

<a name="periodspecializationinitial"></a>

<details>
<summary>Arithmetic specialization of a Weyl module · <code>PeriodSpecializationInitial</code></summary>

[Lean source](../PeriodSpecializationInitial.lean) · [Supporting files](../PeriodSpecializationInitial/)

`SharpPeriods.SpecializationInitial.verified` certifies the Bernstein results of [`PeriodSpecializationGraded`](#periodspecializationgraded) and two additional theorems. For a Weyl module in at least one variable, `criterion` transfers the conic Frobenius dependence of the original module to the associated graded of an exhaustive filtration generated in degree zero. Over an uncountable algebraically closed field of characteristic zero, `exists_rational` produces such an exhaustive filtration and a split rational Bernstein polynomial for any holonomic module satisfying the arithmetic criterion. Any prescribed finite set of sections can be included in the generating set.

* `Normal` uses the horizontal operators and normal Euler operator to close the generators, then applies normal shifts. The coordinate indexed by zero lowers the index by one. Its derivative raises it by one.
* `Words` constructs one integral model containing all the initial classes of a given integral filtration. Frobenius substitution in a monomial multiplies its normal weight by the prime.
* `Initial` passes the highest normal weight part of a relation to the graded module. Uniform saturation of the filtered pieces is needed because the index varies with the prime. The exceptional set may depend on the chosen vector and model, but works at **every** index.
* `Theorem` keeps a nonzero coefficient at the highest weight, preserves cotangent homogeneity and applies the graded Euler theorem.

The Bernstein roots are measured on the normal Euler operator plus the integer grade. The integer filtration here depends on generators. It does not, by itself, specify Hodge filtrations, a pure or mixed Hodge object, or topological nearby cycles.

</details>

<a name="periodspecializationroots"></a>

<details>
<summary>Normalization of rational Bernstein roots · <code>PeriodSpecializationRoots</code></summary>

[Lean source](../PeriodSpecializationRoots.lean) · [Supporting files](../PeriodSpecializationRoots/)

`SharpPeriods.SpecializationRoots.verified` combines the arithmetic Bernstein certificate with a construction of the decreasing rational filtration on a left differential module. Its input is an exhaustive integer Weyl filtration with a split rational Bernstein polynomial. The construction itself uses only characteristic zero.

* `Spectral` treats products of shifted operators modulo a stable subspace. An unwanted root can be cancelled when the same vector is annihilated by a product missing that root.
* `Bounds` defines the rational step at index $a$ by permitting only roots at least $a-1$ modulo every integer step. Bernstein polynomial bounds place it between two integer steps. Normal multiplication and differentiation shift the index by $1$ and $-1$, respectively.
* `Rational` gives a common denominator for all jumps and uniform nilpotence of $t\partial_t-(a-1)$ on each grade. The structure `PreV` records these spectral laws, the differential action and exhaustiveness.
* `Theorem` proves an interval calculation for any such filtration. A map that respects the Euler action and is continuous for the two filtrations preserves every step.

The elementary construction also works when the integer filtration is not separated. Coherence over the differential operators of order zero in the normal filtration and division by the coordinate are separate properties.

</details>

<a name="periodspecializationcanonical"></a>

<details>
<summary>Canonical rational specialization · <code>PeriodSpecializationCanonical</code></summary>

[Lean source](../PeriodSpecializationCanonical.lean) · [Supporting files](../PeriodSpecializationCanonical/)

`SharpPeriods.SpecializationCanonical.verified` is a closed certificate of existence, uniqueness, positive division and strictness. The existence implication applies to a holonomic Weyl module satisfying the [arithmetic criterion](#periodspecializationcenter) over an uncountable algebraically closed field of characteristic zero. Uniqueness and strictness apply to any two rationally specializable modules in characteristic zero.

The normal coordinate $t$ is the first coordinate. `KM` records exhaustive decreasing steps $V^a$, for rational $a$, with discrete jumps of bounded denominator. The operator $\partial_t t-a$ acts locally nilpotently on each graded piece. The steps are finitely generated over the operators generated by $t$, tangential coordinates and derivatives, and $\partial_t t$. Multiplication by $t$ maps $V^a$ onto $V^{a+1}$ for $a\gt 0$. These are the global affine left-module conventions.

* `Coherence` proves Noetherianity after adjoining the normal coordinate, allowing the Euler commutator. It then bounds the finite generation of any stable submodule of each integer step.
* `Division` proves positive surjectivity for the [normalized filtration](#periodspecializationroots) by excluding zero as a root. Stabilization of kernels gives injectivity for every such filtration.
* `Strict` proves continuity of differential maps, then bounds how far an element of the image must be divisible by $t$ to have a lift in a given filtered step. Separating the roots on the two sides of the index gives strictness at the original step.
* `Theorem` assembles the certificate, including the arithmetic Bernstein proof.

Strictness means equality between the image of each step and the intersection of the target step with the entire image. This is strictness for $V$. It does not assert compatibility of $V$ with a given Hodge or weight filtration.

</details>

<a name="periodspecializationgraph"></a>

<details>
<summary>Rational specialization along a polynomial · <code>PeriodSpecializationGraph</code></summary>

[Lean source](../PeriodSpecializationGraph.lean) · [Supporting files](../PeriodSpecializationGraph/)

`SharpPeriods.SpecializationGraph.verified` proves that the graph of every polynomial applied to an arithmetic holonomic Weyl module again has both properties. In characteristic zero over an uncountable algebraically closed field, it has a unique [rational Kashiwara–Malgrange filtration](#periodspecializationcanonical). Differential module maps give strict maps of graph filtrations. The equation may have singular zero locus or vanish identically.

* `Polynomial` bounds growth after adjoining a polynomial variable or a delta distribution at zero.
* `Graph` uses a polynomial shear of the delta extension. It proves the explicit formulas on $M[\partial_t]$. The actions are $t=p-\partial/\partial(\partial_t)$, multiplication by $\partial_t$, the original positions, and $\partial_i-(\partial_i p)\partial_t$.
* `Theorem` identifies the graph map on coefficients and applies the strictness theorem.

Here `AlgebraicBundleNode.Regular` means holonomicity and the arithmetic Frobenius criterion. The certificate concerns the algebraic differential module. In particular it does not compare topological and differential nearby cycles.

</details>

<a name="periodspecializationgrades"></a>

<details>
<summary>Arithmetic holonomicity on every specialization grade · <code>PeriodSpecializationGrades</code></summary>

[Lean source](../PeriodSpecializationGrades.lean) · [Supporting files](../PeriodSpecializationGrades/)

`SharpPeriods.SpecializationGrades.verified` proves that the tangential differential module of each rational V-grade of an arithmetic holonomic Weyl module is again arithmetic holonomic. The same holds on any finite band of V-steps. The result works on the [direct image under the graph](#periodspecializationgraph) of any polynomial, and may be iterated.

* `Subspaces` gives transfer of the arithmetic and growth properties through differential submodules, images and extensions.
* `Restriction` gives the kernel of any fixed power of the normal coordinate and the cokernel of that coordinate minus one.
* `Degrees` shows that a homogeneous vector in the associated graded integer module vanishing under restriction at one must be killed by a power of the normal coordinate.
* `Bands` bounds that power uniformly on each homogeneous degree by its Euler spectrum. Restriction at one together with the bounded torsion result gives the assertion on that degree. Finite extensions then give entire bands.
* `Theorem` uses [uniqueness of the normalized filtration](#periodspecializationcanonical) and spectral bounds to place each rational subquotient inside an integer band.

The resulting tangential Weyl action is on the genuine image of $V^a$ in the quotient by $V^{\gt a}$. The theorem does not assume arithmeticity of the resulting grade. It concerns the differential modules used for nearby and vanishing cycles. Geometric or topological identification of these functors is a further comparison problem.

</details>

<a name="periodspecializationnearby"></a>

<details>
<summary>Differential nearby and vanishing cycles · <code>PeriodSpecializationNearby</code></summary>

[Lean source](../PeriodSpecializationNearby.lean) · [Supporting files](../PeriodSpecializationNearby/)

`SharpPeriods.SpecializationNearby.verified` combines [arithmetic specialization](#periodspecializationgrades) with the functorial properties of any coherent rational left V-filtration in characteristic zero.

* `Exact` constructs the map induced by a differential morphism and proves that it preserves injections, surjections and exactness in the middle of a sequence.
* `Nilpotence` proves that $N_a=\partial_t t-a$ is horizontal and nilpotent on the whole grade at $a$. The filtration only requires local nilpotence. Noetherianity supplies one exponent for each grade. The induced maps commute with these operators.
* `Variation` constructs $t$ and $\partial_t$ between adjacent grades. Both are isomorphisms away from the jump between grades zero and one. At that jump the two compositions are the nilpotent operators on the respective grades.

These are statements on left differential modules. At the unipotent jump the algebraic canonical map is normal differentiation from grade one to grade zero and the variation map is multiplication by the coordinate in the opposite direction. The certificate uses the unscaled Euler nilpotent. It omits the Tate twist, the complex comparison factor and the comparison with topological nearby or vanishing cycles.

</details>

<a name="periodspecializationorigin"></a>

<details>
<summary>Specialization of smooth affine cohomology diagrams · <code>PeriodSpecializationOrigin</code></summary>

[Lean source](../PeriodSpecializationOrigin.lean) · [Supporting files](../PeriodSpecializationOrigin/)

`SharpPeriods.SpecializationOrigin.verified` groups the [arithmetic Weyl specialization theorem](#periodspecializationnearby) and its geometric application. On an arbitrary smooth complex affine base with exact differential coordinates, take a finite affine diagram smooth over the base. In every degree, its relative de Rham differential module has canonical rational specialization on the graph of every polynomial in those coordinates. The arithmetic criterion and holonomicity hold on every grade.

`Origin` is the closure of these modules under differential submodules, quotients, extensions, adjoining an affine coordinate, the closed coordinate embedding, polynomial graphs, rational V-grades, one-axis direct image, and the kernel or cokernel of a normal coordinate. `Origin.regular` proves arithmeticity and holonomicity at every finite stage. `Origin.filtration` and `Origin.specialize` construct and iterate the graph specialization.

The diagram assertion is on the ordinary Kähler cohomology of the actual diagram. The closure is a class of differential module constructions. It does not postulate or construct Hodge structures, Betti nearby cycles, or an equivalence with Saito's entire category.

</details>

## Graph filtrations on a smooth base

To pass from a polynomial in chosen coordinates to an arbitrary regular function, follow the [intrinsic affine construction](#periodspecializationaffine) and restriction to smaller opens. The [mixed comparison](#periodspecializationcomparison) tracks Hodge and weight steps when those data are supplied.

<a name="periodspecializationlaurent"></a>

<details>
<summary>Specializing the structure sheaf along an arbitrary regular function · <code>PeriodSpecializationLaurent</code></summary>

[Lean source](../PeriodSpecializationLaurent.lean) · [Supporting files](../PeriodSpecializationLaurent/)

`SharpPeriods.SpecializationLaurent.verified` extends the [affine specialization results](#periodspecializationorigin) from polynomials in the base coordinates to the structure sheaf with **any** function $g$ in a smooth complex affine coordinate ring $R$. The base has an exact coframe, as on a standard smooth chart.

* `Derivation` uses the relative de Rham complex of the identity morphism to prove arithmetic holonomicity of the coordinate Weyl action on the structure sheaf. It extends derivations to $R[s,1/s]$.
* `Frame` adjoins the coordinate $t=s+g$. Its dual normal field is ordinary differentiation in $s$. The tangential fields are $\delta_i-\delta_i(g)\partial_s$.
* `Parts` maps principal parts of Laurent polynomials to $R[\partial_t]$. A pole of order $k+1$ gives $(-1)^k/k!$ times the basis vector $\partial_t^k$. The normalization makes the map commute with the differential operators.
* `Theorem` proves surjectivity, all operator identities and the arithmetic criterion and growth bound for the graph and its rational V-grades.

Here the affine differential modules are taken over the polynomial Weyl ring of the chosen coordinates. Multiplication by arbitrary elements of $R$ need not preserve these particular Weyl filtration steps. Passing to the intrinsic filtration over $R$ requires an additional construction.

</details>

<a name="periodspecializationrelative"></a>

<details>
<summary>Rational graph specialization of a coherent algebraic connection · <code>PeriodSpecializationRelative</code></summary>

[Lean source](../PeriodSpecializationRelative.lean) · [Supporting files](../PeriodSpecializationRelative/)

`SharpPeriods.SpecializationRelative.verified` includes the arithmetic specialization results through `SpecializationLaurent.Claims`. On a smooth affine chart over ℂ with an exact coframe, it constructs the rational Kashiwara–Malgrange filtration for the graph of any regular function and any connection on a finitely generated module. It works over the whole coordinate ring. The jumps lie on a discrete rational grid, and the shifted Euler operator has a uniform nilpotence exponent at each grade. The proof uses the left-module convention with operator ∂ₜt − α on the grade at α.

- `Module` and `Unique` define the intrinsic graph module M[∂ₜ], normal and tangential operators, and generation over regular scalar functions and differential operators of V-order zero. Spectral elimination and cofinality prove equality of any two filtrations satisfying these axioms.
- `Scalar` takes the span over all regular functions of the filtration constructed over the coordinate Weyl algebra. The Leibniz rule proves stability under every regular vector field.
- `Tensor` and `Compare` express the filtration on M[∂ₜ] as the image of the scalar filtration tensored with M. Every module map preserves the steps. A surjection takes both sides of each jump onto their counterparts.
- `Division` and `Flags` prove bijective multiplication by t at positive indices, also after intersection with decreasing coefficient flags satisfying the stated cancellation condition. The zero submodule and kernels of maps to projective modules satisfy cancellation over reduced rings. The proof accounts for the components on which the function vanishes identically.

This constructs an algebraic filtration. It does not construct a mixed Hodge structure or identify the graded pieces with topological nearby cycles.

</details>

<a name="periodspecializationbasechange"></a>

<details>
<summary>Étale transport of rational graph filtrations · <code>PeriodSpecializationBaseChange</code></summary>

[Lean source](../PeriodSpecializationBaseChange.lean) · [Supporting files](../PeriodSpecializationBaseChange/)

`SharpPeriods.SpecializationBaseChange.verified` includes `SpecializationRelative.Claims`. For a formally étale map of complex algebras with smooth source, it proves compatibility of the rational graph filtrations with semilinear maps of coherent coefficient modules. If the image generates the target module, the span over the target ring of the image of each step is exactly the corresponding target step. This applies to étale pullback and restriction to open subschemes.

`Fields` proves the chain rule using finite projectivity of Kähler differentials. Every vector field in the source extends across the formally étale map. `Scalar` uses these two facts in opposite directions to show stability and finite generation after change of ring. `Theorem` treats coefficients using the tensor expression for the filtration.

The result takes a uniformly specializable scalar graph over the source. On a chart with an exact coframe this input is automatic. The action on the jet coefficients is semilinear. Commutation with tangential action needs a horizontal comparison of the two connections.

</details>

<a name="periodspecializationaffine"></a>

<details>
<summary>Graph specialization on a smooth affine base · <code>PeriodSpecializationAffine</code></summary>

[Lean source](../PeriodSpecializationAffine.lean) · [Supporting files](../PeriodSpecializationAffine/)

`SharpPeriods.SpecializationAffine.verified` constructs the rational filtration on the graph of any regular function with coefficients in any finitely generated module with flat connection over a smooth complex algebra. It includes the étale change-of-ring theorem and gives strict positive division for projective coefficient modules with saturated flags. No global coordinate frame or hypothesis on the zero divisor is required.

- `Localization` clears denominators of jets and detects membership in a submodule by restriction to a finite principal cover.
- `Cover` compares two local scalar filtrations on a double localization. Intersecting their inverse images gives a submodule whose localization recovers each given step.
- `Glue` clears denominators of the local differential generators to prove global finite generation. It refines the jump grids to one common grid, takes a common nilpotence exponent at each grade, and proves positive division by checking membership locally.
- `Theorem` combines the scalar construction with the tensor formula and records uniqueness.

The existence statement concerns algebraic graph modules. It supplies no numerical bound on the grid denominator or generators.

</details>

<a name="periodspecializationsheaf"></a>

<details>
<summary>Rational specialization on the smooth affine site · <code>PeriodSpecializationSheaf</code></summary>

[Lean source](../PeriodSpecializationSheaf.lean) · [Supporting files](../PeriodSpecializationSheaf/)

`SharpPeriods.SpecializationSheaf.verified` applies to algebraic bundles with connection on a smooth scheme over ℂ. For every affine open and every regular function there, the canonical graph filtration on regular sections exists. It has coherent steps over the order-zero specialization operators, a rational grid and uniform nilpotence at each grade. Restriction to a smaller affine open takes the sections on either side of any jump to generators of the corresponding local sections.

- `Restriction` and `Extension` clear denominators of vector bundle sections on principal opens. On overlaps one extra power of the defining function suffices because regular sections agree whenever all their evaluations at complex points agree.
- `Finite` and `Projective` prove finite projectivity of sections on any affine open and generation after restriction.
- `Theorem` lifts the local retractions of algebraic subbundles to affine retractions, proving the saturation condition for positive division. It also combines the affine construction with the formally étale compatibility theorem.

This works on the affine site and uses the actual sheaf restrictions. The rational grid is chosen separately for each affine open and function.

</details>

<a name="periodspecializationpiece"></a>

<details>
<summary>Specialized tangential differential modules · <code>PeriodSpecializationPiece</code></summary>

[Lean source](../PeriodSpecializationPiece.lean) · [Supporting files](../PeriodSpecializationPiece/)

`SharpPeriods.SpecializationPiece.verified` treats the actual rational grades of the intrinsic graph filtration over smooth affine complex algebras. The grade is the image of the step Vᵅ modulo the union of the higher steps. It is supported on the zero locus of the regular function.

- `Arrow` constructs the tangential flat connection on the graph and functorial maps on its grades.
- `Variation` descends the connection, gives a horizontal nilpotent N = ∂ₜt − α on each grade, and proves the two composition laws for t and ∂ₜ. At α = 0 both compositions give N on their respective grades. Away from this jump both arrows are isomorphisms.
- `Generation` proves finite differential generation of the grade using the nilpotence exponent and generators of a graph step.
- `Theorem` proves naturality and gives the induced horizontal comparison on the grades.

These algebraic statements do not identify the grades with the topological nearby- or vanishing-cycle functors.

</details>

<a name="periodspecializationflags"></a>

<details>
<summary>Weight, Hodge and specialization filtrations · <code>PeriodSpecializationFlags</code></summary>

[Lean source](../PeriodSpecializationFlags.lean) · [Supporting files](../PeriodSpecializationFlags/)

`SharpPeriods.SpecializationFlags.verified` applies to specified graded-polarizable data on a smooth geometric realization. It includes the intrinsic graph-specialization certificate for general vector bundles.

`Split` constructs, on each affine open, a projection onto each weight step that preserves every Hodge step. The proof uses projective lifting and the subbundles realizing the Hodge steps on the weight quotients. The projections need not be horizontal.

`Compatible` prolongs these projections to the graph. They preserve both sides of every V-jump for every regular function because the canonical filtration is obtained by tensoring the scalar filtration. The theorem proves the intersection and sum identities expressing compatibility of the three filtrations. The action of the graph coordinate on positive steps is bijective also after intersection with either of the imposed coefficient flags or both. Differentiation in the normal direction and along algebraic vector fields respects the shifted Hodge indices.

`Theorem` proves finite generation over the coordinate ring within each graph Hodge step, exhaustiveness, an upper cutoff and generation in sufficiently low descending indices by the normal derivative. The Hodge index of the coefficient of ∂ₜʲ is p+j+1 in this convention for left differential modules.

The mixed Hodge structures and the weight and Hodge subbundles are inputs. The filtration and its compatibility with these subbundles are proved.

</details>

<a name="periodspecializationmonodromy"></a>

<details>
<summary>Relative monodromy on algebraic specialization grades · <code>PeriodSpecializationMonodromy</code></summary>

[Lean source](../PeriodSpecializationMonodromy.lean) · [Supporting files](../PeriodSpecializationMonodromy/)

`SharpPeriods.SpecializationMonodromy.verified` constructs the unique relative monodromy filtration on every rational grade of the graph module for a smooth realization with specified graded-polarizable mixed data. It allows every nondecreasing assignment of integer centers to the initial weights, including the different shifts for nearby and vanishing cycles. The grade, its tangential connection and the operator N are the explicit ones in `SpecializationPiece`.

`Weights` descends the algebraic weight projections to the specialization grade. They commute with N and preserve the induced Hodge steps. Thus taking the joint Hodge and weight step commutes with passing to the grade.

`Operators` proves tangential transversality, the normal operator shifts and the positive-index filtered isomorphisms. The induced Hodge steps are exhaustive, eventually zero and finitely generated over the ring.

`Monodromy` applies the relative monodromy theorem to the induced weights. The relative filtration is horizontal and compatible with the weight and Hodge steps. The adjacent normal arrows preserve the relative filtrations for the same choice of centers.

These filtrations are on algebraic differential modules. The results do not construct mixed Hodge modules on their singular supports or compare them with topological nearby cycles.

</details>

<a name="periodspecializationcomparison"></a>

<details>
<summary>Mixed comparison including every regular graph specialization · <code>PeriodSpecializationComparison</code></summary>

[Lean source](../PeriodSpecializationComparison.lean) · [Supporting files](../PeriodSpecializationComparison/)

`SharpPeriods.SpecializationComparison.verified : Claims` specializes the algebraic, filtered and derived comparison to `GeometricGlobal.image P d` for the same stable relative system on its given smooth base. It also includes the intrinsic specialization, arithmetic origin, relative monodromy and abstract operation certificates.

The input is a regular realization with prescribed graded-polarizable bifiltration. The alternative filtered-left formulation accepts a category satisfying the stated differential-module operations and a supported realization. The unique sheaf isomorphism transfers the prescribed flags and graded polarizations. For a separately specified target bifiltration, strict agreement holds exactly when the Betti flags agree.

`Exchange` and `Comparison` take this same sheaf map on each affine open and each regular function. They give its formula on graph coefficients and rational specialization grades. Both sides of every V-jump, the Hodge and weight steps, and the uniquely determined relative monodromy steps correspond. The horizontal comparison intertwines the shifted Euler operator and the canonical and variation arrows. The result works with the constructed filtrations or any rational filtrations satisfying the intrinsic axioms.

The rational filtration and relative monodromy are constructed on algebraic differential modules. The result does not construct Hodge data from an unfiltered local system, or assert the topological nearby-cycle comparison for arbitrary singular objects.

</details>

## Restriction and nearby cycles on a hypersurface

For a smooth equation, read the [variation exact sequence](#periodspecializationexact) to identify the kernel and cokernel of multiplication by the equation. The [Betti comparison](#periodtransversebetti) requires a smooth flat bundle and simple zeros.

<a name="periodspecializationexact"></a>

<details>
<summary>Restriction of a singular differential module · <code>PeriodSpecializationExact</code></summary>

[Lean source](../PeriodSpecializationExact.lean) · [Supporting files](../PeriodSpecializationExact/)

The entry point is `SharpPeriods.SpecializationExact.verified : Claims`.
For a left differential module `N` and a smooth equation `g`, it proves
the horizontal exact sequence

```text
0 → ker(g on N) → φ₁ N → ψ₁ N → N/gN → 0.
```

Here the middle objects are sections supported on the hypersurface in
graph grades zero and one. Their map is induced by the target coordinate
`t`. These are the underlying differential modules of unipotent vanishing
and nearby cycles and their variation in
[Saito, *A young person's guide to mixed Hodge modules*, (2.1.9) and §B.6](https://arxiv.org/pdf/1605.00435).
The Tate shift on the nearby object does not change the differential
module. The two end groups are the cohomology of the two-term algebraic
restriction complex with differential multiplication by `g`.

**Hypotheses**

The graph has the strict rational specialization of
[PeriodSpecialization](#periodspecialization) and discrete
steps below grade one. The ring is Noetherian, and the graph has a
tangential operator induced by an ambient normal derivative.
There is **no finiteness hypothesis on N**. The coherent increasing
filtration may have arbitrarily many nonzero steps. Multiplication by
`g` may have a kernel.

**Proof**

* `Cokernel` uses the two Euler eigenvalues zero and minus one. The
  first detects the cokernel on grade one. The second shows that the
  preimage of grade one under multiplication by `g` lies in grade zero.
* `Positive` proves that the positive filtration has no `g`-torsion.
  Strictness makes its torsion divisible by `g` at a **fixed** coherent
  order. Noetherianity gives a uniform annihilator at that order.
* `Stage` trims the normal derivative order on the graph. Every section
  killed by the source equation at any rational grade comes from a constant
  representative at that grade.
* `Variation` builds all three maps in the sequence and computes their
  kernels and images. `Theorem` proves that each map commutes with
  tangential operators.

This computes the underlying principal restriction. It does not identify
a geometric direct image or construct a perverse sheaf.

</details>

<a name="periodspecializationcycles"></a>

<details>
<summary>Differential modules on a hypersurface · <code>PeriodSpecializationCycles</code></summary>

[Lean source](../PeriodSpecializationCycles.lean) · [Supporting files](../PeriodSpecializationCycles/)

`SharpPeriods.SpecializationCycles.verified : Claims` identifies
the differential modules obtained as the kernel and cokernel of
unipotent variation. It uses the
[horizontal exact sequence](#periodspecializationexact)
without any ambient finite-rank assumption.

* `Represent` identifies the module on the hypersurface with
  the kernel of the equation on a rational graph grade. It
  matches the tangential actions in these two descriptions.
* `Diagonal.horizontal` lifts vector fields on the hypersurface to
  show that variation respects the connection.
* `Cokernel.equiv` identifies a differential cokernel with the
  quotient by the equation. `Cokernel.pullback` proves
  horizontal tensor base change.
* `Kernel.equiv` identifies a differential kernel with the
  ambient sections killed by the equation. `Kernel.tor`
  identifies the induced action using tangential fields
  annihilating the equation.

These calculations are on the underlying modules. They give the
two degrees of restriction by a principal non-zero-divisor.

</details>

<a name="periodspecializationsmooth"></a>

<details>
<summary>Ordinary connections and unipotent nearby cycles · <code>PeriodSpecializationSmooth</code></summary>

[Lean source](../PeriodSpecializationSmooth.lean) · [Supporting files](../PeriodSpecializationSmooth/)

[`SharpPeriods.SpecializationSmooth.verified : Claims`](../PeriodSpecializationSmooth/Theorem.lean)
identifies the algebraic module on a smooth hypersurface obtained from
the unipotent graph grade. It also identifies the actions of tangent
vector fields. The input is the graph filtration, its positive
strictness and its discreteness below grade one. The ambient source
module is finite over the ring of functions.

* [Ordinary](../PeriodSpecializationSmooth/Ordinary.lean) starts at a sufficiently low step where
  the exhaustive filtration contains every generator. A normal
  derivative on the ordinary module makes the Euler image divisible
  by the equation. On each grade below one, the scalar shift is
  invertible, so nilpotence forces the next step to equal the whole
  module. The strict positive shift then identifies the sections above
  grade one with multiples of the equation.
* [Restriction](../PeriodSpecializationSmooth/Restriction.lean) forms the unipotent graph grade
  using finite normal jets and takes the kernel of the source equation.
  Every element of this kernel comes from a constant jet. Normal
  derivatives can be removed successively without changing its class.
  The resulting isomorphism is canonical on sections modulo the
  equation.
* [Action](../PeriodSpecializationSmooth/Action.lean) descends tangential operators through the
  graph quotient. [Theorem](../PeriodSpecializationSmooth/Theorem.lean) proves the comparison with
  any model of the restriction intertwines these operators.

For the graph and unipotent nearby-cycle conventions see
[Saito, *A young person's guide to mixed Hodge modules*, §§2.1, B.3
and B.6](https://arxiv.org/pdf/1605.00435). This calculation concerns
the differential module and does not assert a comparison with the
topological nearby-cycle functor for arbitrary singular sheaves.

</details>

<a name="periodspecializationetale"></a>

<details>
<summary>Smooth graph restrictions · <code>PeriodSpecializationEtale</code></summary>

[Lean source](../PeriodSpecializationEtale.lean) · [Supporting files](../PeriodSpecializationEtale/)

[`SharpPeriods.SpecializationEtale.verified : Claims`](../PeriodSpecializationEtale/Theorem.lean)
has three parts.

1. On a smooth algebra over a field, coordinates with dual derivations
   whose differentials span the cotangent module give an étale map to
   affine space. [Coordinates](../PeriodSpecializationEtale/Coordinates.lean) proves this using
   the Jacobi–Zariski sequence.
2. Given a map from any smooth affine variety to a smooth chart with
   such an exact coframe, the graph inside the product is obtained by
   exactly one principal hypersurface per coordinate, followed by one
   principal open restriction. [Sequence](../PeriodSpecializationEtale/Sequence.lean) works in
   characteristic zero and requires no dominance of the map.
3. Each tangent vector field on such a hypersurface lifts to an
   ambient vector field annihilating the defining equation.

[Frame](../PeriodSpecializationEtale/Frame.lean) transports exact differential bases by étale maps
and base change. At each step, subtract the specified value of the
first relative coordinate. Its dual derivative takes the equation to
one. [Cartier](../PeriodSpecializationEtale/Cartier.lean) proves the equation is a non-zero-divisor
by stabilizing the sequence of kernels of its powers. [Cut](../PeriodSpecializationEtale/Cut.lean)
corrects an infinitesimal lift in the normal direction and proves
smoothness. [Face](../PeriodSpecializationEtale/Face.lean) keeps the remaining exact coframe.
With no coordinates left, [Section](../PeriodSpecializationEtale/Section.lean) splits the
unramified section by projectivity and identifies it as localization
at one element. This last restriction isolates the desired branch
even when several points have the same coordinate values.

</details>

<a name="periodspecializationmodules"></a>

<details>
<summary>Algebraic pullbacks through nearby cycles · <code>PeriodSpecializationModules</code></summary>

[Lean source](../PeriodSpecializationModules.lean) · [Supporting files](../PeriodSpecializationModules/)

The entry point is `SharpPeriods.SpecializationModules.verified : Claims`.
On a smooth complex affine chart, `Differential` is a module with a flat
action of algebraic vector fields. `Change` gives tensor base change and
transports the connection as a one-form. `Model` records its matrix in
a finite free basis. The `model` construction uses the actual covariant
derivatives of that basis and an exact differential coframe.

**Hypersurfaces**

For an equation `g` with a normal derivative `d(g)=1`,
`Specializable` uses a rational filtration on the graph module and
the compatibility and strictness on weight quotients from
[PeriodSpecialization](#periodspecialization).
`Identification` specifies the underlying object of unipotent nearby
cycles by the kernel of `g` on the graph grade, with its tangential
action. This is the supported-module convention for left differential
modules. It does not assume that this object is ordinary pullback.

On a module finite over the affine coordinate ring,
[PeriodSpecializationSmooth](#periodspecializationsmooth)
computes the kernel explicitly. `Identification.change` proves tensor
base change and horizontality, using a lift of every vector field on
the divisor that kills the equation. `Slice.pullback` therefore
identifies unipotent nearby cycles with ordinary restriction in this
case.

**The class and the finite test**

`Operations C` asks for membership in a class of differential modules
after a smooth external product, restriction to a principal open and
unipotent nearby cycles on a smooth principal hypersurface. On a
smooth affine chart with `k` exact coordinates, `Operations.pullback`
deduces closure under every map from a smooth complex affine variety
into that chart. It uses the
[graph factorization](#periodspecializationetale)
and transitivity of tensor base change. The source module need only
be finite over the coordinate ring. The map need not be dominant.

For a single free object, `Admitted C P k` only requires the external
product followed by `k` cuts and one principal restriction.
`Admitted.models` obtains a member of the class with the pulled-back
one-forms in a free basis. The result can be used without a universal
category.

The operations are an algebraic fragment of the mixed Hodge module
requirements in [Saito, *Mixed Hodge Modules*, §§4.1–4.2](https://ems.press/journals/prims/articles/3552).
No polarization, perverse sheaf, or comparison with a geometric
direct image is constructed here. Specialization of an extension
across a boundary is a separate requirement.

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

* `Pullback` proves that the kernel of multiplication by $g$ on
  $\mathrm{Gr}^1_V$ is canonically $S\otimes_R L$, with the unique flat
  pullback connection. Constant jets give the isomorphism. A primitive
  in the jet variable reduces an arbitrary supported representative to
  order zero without losing any saturated coefficient filtration.
* `SectionsOfPullback` and `Horizontal` prove the quotient and chain rule
  on arbitrary affine opens for the categorical pullback of two matching
  regular geometric realizations. Solution fiber functionals detect
  generation of algebraic sections via maximal submodules.
* `global` in [`Geometric.lean`](../PeriodTransverseSpecialization/Geometric.lean)
  applies directly to $\mathrm{GeometricGlobal.image}$ for any two
  compatible pairs. `Window` specifies the isomorphism and the exact
  weight and Hodge tests on the original relative Betti fibers.
  `matched` identifies independently given flags when their fibers agree.
  The relative monodromy step at $k$ is the sum of the weight steps
  with center at most $k$.
* `Direct` gives a unique expansion in powers of the chosen normal
  derivative on the supported module. All coefficients stay in the
  same weight step. At Hodge index $p$, coefficient $j$ uses the
  original decreasing index $p+j+1$, including the graph shift.

The supported comparison is canonical. The expansion of the full grade
uses the indicated normal vector field. The proof concerns the algebraic
graph module and restrictions of smooth realizations. It does not
identify topological nearby cycles over a singular zero locus.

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

**Nearby cycles and the specialization map**

[Logarithm](../PeriodTransverseBetti/Logarithm.lean) uses the projection $p$ from
$`\{(y,w)\mid\exp w=g(y)\}`$ to the ambient space. For a map $i$ into
the zero fiber, [Image](../PeriodTransverseBetti/Image.lean) computes $i^{-1}Rp_*p^{-1}A$ for
sheaves of complex vector spaces. [Realization](../PeriodTransverseBetti/Realization.lean) uses
the specialization map from $i^{-1}A$, induced by the unit and an
injective resolution. [Monodromy](../PeriodTransverseBetti/Monodromy.lean) lifts translations by
each $c$ with $\exp c=1$ to this resolution.

The `topological` field concerns a function that is a coordinate near
the image of $i$ and a sheaf with a local finite frame there. The
specialization map is invertible, its distinguished cone vanishes, and
every deck translation acts by the identity. Over a cofinal system of
polydiscs the logarithm space is a product of a half-plane and discs.
The proof calculates the cohomology of constant coefficients there
using the singular resolution, then uses the local frames and stalks.
[Shifts](../PeriodTransverseBetti/Shifts.lean) extends the calculation to shifted objects with
the convention $\psi_g[-1]$.

**Algebraic and analytic comparisons**

* `pointwise` identifies simple zeros with the smooth effective Cartier
  condition on the actual quotient ring. [SmoothFiber](../PeriodTransverseBetti/SmoothFiber.lean)
  splits the conormal sequence using a vector field with $dg=1+cg$.
  [Divisor](../PeriodTransverseBetti/Divisor.lean) identifies all complex points of the divisor
  scheme with the analytic zero fiber.
* `bundle` works for every locally free finite type algebraic flat
  bundle $F$. [Analytic](../PeriodTransverseBetti/Analytic.lean) identifies
  $\psi_g[-1]\bigl(\mathrm{DR}(F)[d]\bigr)$ with
  $i^{-1}\mathrm{DR}(F)[d-1]$ through the horizontal sheaf. It also
  identifies the stalks with the fibers of the part of
  $\mathrm{Gr}^1_V$ killed by $g$. Constant jets determine the
  comparison uniquely. The grades below one and the nilpotent operator
  at one vanish.
* [Filtrations](../PeriodTransverseBetti/Filtrations.lean) tests algebraic membership in each
  given weight or Hodge subbundle on the entire complex zero fiber.
  For the full nearby grade, the coefficient of normal derivative
  order $j$ at graph Hodge index $p$ uses the original index
  $p+j+1$. The weight index is unchanged. The expansion uses a
  chosen normal vector field.
* `pair` compares regular realizations of compatible relative Betti
  systems, including `GeometricGlobal.image`. The map on constant jets
  reads the same period class as the inverse image of the Betti sheaf.
  [Normalized](../PeriodTransverseBetti/Normalized.lean) proves commutativity and uniqueness
  for the shifted comparison with the complexified rational system.
* `canonical` applies to the actual pulled-back algebraic pair when
  its relative system is stable. [Products](../PeriodTransverseBetti/Products.lean) proves this
  stability after base change of a locally trivial pair. In that case
  `divisor` constructs the comparison from just the original pair and
  the pointwise differential test.

The [algebraic graph comparison](#periodspecializationcomparison)
also treats regular functions with critical zeros. The topological
comparison here requires transversality. Mixed filtrations and
polarizations, when used, are specified data. This result does not
construct the category of mixed Hodge modules or prove nearby-cycle
comparison on a singular zero fiber.

</details>

## Regular singularities on strata and at infinity

[Generic freeness](#periodspecializationholonomic) gives an open where a holonomic module is a bundle. To control its singularities along curves, check the [category hypotheses](#periodspecializationcategory), especially extension across a missing point. The [curve test](#periodspecializationboundary) includes places at infinity.

<a name="periodspecializationdimension"></a>

<details>
<summary>Polynomial elimination on a cotangent chart · <code>PeriodSpecializationDimension</code></summary>

[Lean source](../PeriodSpecializationDimension.lean) · [Supporting files](../PeriodSpecializationDimension/)

`SharpPeriods.SpecializationDimension.verified : Claims` checks two
algebraic dimension estimates.

* `lower` works over any field. A finite type algebra containing
  an embedded polynomial ring in n variables has Krull dimension
  at least n. We pass to a prime quotient preserving algebraic
  independence, use Noether normalization and transcendence
  degree, and lift prime chains by going up.
* `cotangent` takes a smooth affine chart with n exact differential
  coordinates. Each symbol variable satisfies a nonzero polynomial
  relation over the chart on any closed subset of the cotangent
  space of dimension at most n. The proof uses the injectivity
  of the étale coordinate map and elimination of one variable.

The resulting relations apply directly to the
[order filtration](#periodspecializationholonomic).

</details>

<a name="periodspecializationfree"></a>

<details>
<summary>Generic freeness for differential modules · <code>PeriodSpecializationFree</code></summary>

[Lean source](../PeriodSpecializationFree.lean) · [Supporting files](../PeriodSpecializationFree/)

`SharpPeriods.SpecializationFree.verified : Claims` isolates
the algebraic argument for finite rank without an order filtration.
Let A be a domain and N a module generated under finitely many
additive operators satisfying the product rule. If independent
families over A have bounded size, then N is free of finite rank
after a single principal localization at a nonzero element.

`generic_basis` takes a maximal independent family and clears
denominators simultaneously on the generators and the derivatives
of the family. The saturation of its span under powers of the
common denominator is stable under the operators. Differential
generation makes the saturation all of N. `BasisOn.localized`
transfers the basis to any module realizing this tensor base change.
`generic_rank` gives the rank hypothesis from a finite module over
the fraction field. No bound on the denominator is asserted.

</details>

<a name="periodspecializationholonomic"></a>

<details>
<summary>Ordinary locus of a holonomic differential module · <code>PeriodSpecializationHolonomic</code></summary>

[Lean source](../PeriodSpecializationHolonomic.lean) · [Supporting files](../PeriodSpecializationHolonomic/)

`SharpPeriods.SpecializationHolonomic.verified : Claims` proves
that a differential module on an integral smooth affine complex
chart with an exact coframe becomes finite free on a nonempty
principal open if it has a good filtration with characteristic
variety of dimension at most the chart dimension. See
[Saito, *A young person's guide to mixed Hodge modules*, §B.1](https://arxiv.org/pdf/1605.00435)
for the filtered differential-module setting.

* `Good` records coherent exhaustive increasing filtration steps,
  the action of commuting coordinate derivatives, and generation
  of the filtration from one step.
* `Good.ideal` tests annihilation of the associated graded module
  degree by degree. Its definition uses the actual ordered
  derivatives on representatives of every filtration step.
* `Good.power` extracts a unary relation for each derivative from
  [the dimension estimate](#periodspecializationdimension).
  The product of leading coefficients lowers order past the sum of
  the orders of these relations. Descent reduces every section to
  one coherent step after localization.
* `free_on` and `localized` give a basis for every differential
  module realizing the indicated algebraic pullback.

This result proves generic ordinariness. Regular singularity also
requires specialization of the category along curves and at the
boundary, as in [the categorical theorem](#periodspecializationcategory).

</details>

<a name="periodspecialization"></a>

<details>
<summary>Strict rational specialization of a boundary extension · <code>PeriodSpecialization</code></summary>

[Lean source](../PeriodSpecialization.lean) · [Supporting files](../PeriodSpecialization/)

[`SharpPeriods.Specialization.verified : Claims`](../PeriodSpecialization/Theorem.lean)
proves a local criterion for an algebraic connection to have a logarithmic
lattice with rational exponents. The inputs concern the filtered extension.
Finite generation, spanning on the puncture and the residue annihilator of
the logarithmic lattice are conclusions. The construction applies to a
smooth hypersurface with a chosen normal derivative, including a point on
a smooth curve.

**Input and proof**

* [Localization](../PeriodSpecialization/Localization.lean) uses a stalk $N$ and its localization
  $M=N[1/t]$. A finite rank on the puncture and an exhaustive increasing
  filtration $F$ give one step $F_p$ whose image spans there. Sections of
  $N$ killed by powers of $t$ are allowed.
* [Coherence](../PeriodSpecialization/Coherence.lean) proves that for every $\alpha\gt 0$ the image
  of $V^\alpha$ on the puncture equals the image of $F_p\cap V^\alpha$.
  Multiply a section by enough powers of $t$ to put it in $F_p$, use
  strictness to divide inside $F_p\cap V$, and cancel in $M$. Coherence
  of $F_p$ and Noetherianity give finite generation.
* [Nilpotence](../PeriodSpecialization/Nilpotence.lean) and [Interval](../PeriodSpecialization/Interval.lean) convert
  local nilpotence on the rational grades in $(0,1]$ into a single
  residue annihilator. The Euler operator $t\partial_t$ has exponent
  $\alpha-1$ when $\partial_t t$ has exponent $\alpha$.
* [Jets](../PeriodSpecialization/Jets.lean), [Order](../PeriodSpecialization/Order.lean) and [Graph](../PeriodSpecialization/Graph.lean)
  derive these properties from strict specialization on the graph of
  $t=g$. The summand at $\partial_t^j$ has filtration $F_{p-j-1}$.
  The proof removes the highest normal derivative from a lift of a
  constant section while preserving both filtrations and its image
  under multiplication by the target coordinate. The two Euler actions
  differ by a term in the next grade.
* [Weights](../PeriodSpecialization/Weights.lean) derives positive strictness on the mixed graph
  from strictness on its weight quotients and compatibility of $F,W,V$.
  [Extension](../PeriodSpecialization/Extension.lean) uses the actual localization map and
  compatibility of the algebraic Euler actions.

**Sources and scope**

The left-module conventions and graph operations follow
[Saito, *A young person's guide to mixed Hodge modules*, §§2.1, 3.1,
B.3 and B.6](https://arxiv.org/pdf/1605.00435).
The graded version of strictness uses only part of the compatibility
condition on three filtrations. The criteria omit polarization, the
perverse sheaf, relative monodromy filtrations and Hodge structures.

[Curve](../PeriodSpecialization/Curve.lean) allows every map into the fraction field of an algebraic
curve, including places without an affine center. Its hypothesis
`Extends` supplies the filtered extension of each **algebraic pullback**.
Specialization at divisors inside an affine chart alone does not address
places at infinity. A comparison of punctured analytic local systems alone
does not identify the meromorphic connections there.
[Saito, *Mixed Hodge modules*, §§3.27, 4.1–4.2](https://ems.press/journals/prims/articles/3552)
treats algebraic extendability and the operations on algebraic mixed Hodge
modules. For admissible variations on curves and the role of ramified
covers see [Saito, *On the definition of mixed Hodge modules*, §3.2(iii)–(iv)](https://arxiv.org/pdf/1307.2140).
The Lean criterion in this module does not identify an arbitrary
Gauss–Manin connection with the underlying module of such an object.

</details>

<a name="periodspecializationtraits"></a>

<details>
<summary>Algebraizing all the places in the curve test · <code>PeriodSpecializationTraits</code></summary>

[Lean source](../PeriodSpecializationTraits.lean) · [Supporting files](../PeriodSpecializationTraits/)

[`SharpPeriods.SpecializationTraits.verified : Claims`](../PeriodSpecializationTraits/Theorem.lean)
proves that the algebraic maps into the fraction field used by
[`CurveTest.Test`](../PeriodCurveTest/Trait.lean) all come from smooth
punctured affine curves. The source algebra of the map must be of finite
type. The curve may have poles in its map to the original affine chart,
or its image may lie in a proper closed subset.

* [Normalization](../PeriodSpecializationTraits/Normalization.lean) proves the local parameter is
  transcendental. The integral closure of the polynomial parameter
  ring is a finite Dedekind domain with the given fraction field.
* [Center](../PeriodSpecializationTraits/Center.lean) identifies the original DVR with the local
  ring at its center on this normalization.
* [Etale](../PeriodSpecializationTraits/Etale.lean) and [Chart](../PeriodSpecializationTraits/Chart.lean) use the uniformizer,
  separability of residue fields and flatness over the line to produce
  a principal neighborhood étale over the line.
* [Shrink](../PeriodSpecializationTraits/Shrink.lean) permits including any finite list of regular
  germs as functions on a smaller affine neighborhood.
* [Realize](../PeriodSpecializationTraits/Realize.lean) clears the poles of the images of finitely
  many generators. Inverting just the parameter on the smaller curve
  gives a factorization of the entire map.

The argument works over an algebraically closed field of characteristic
zero. Over the complex numbers, filtered specialization of the algebraic
pullback at the puncture implies the rational residue criterion. The
extension of the filtered module is a separate hypothesis in this root.
No compactification of the original affine chart is required.

</details>

<a name="periodspecializationboundary"></a>

<details>
<summary>The curve test including infinity · <code>PeriodSpecializationBoundary</code></summary>

[Lean source](../PeriodSpecializationBoundary.lean) · [Supporting files](../PeriodSpecializationBoundary/)

`SharpPeriods.SpecializationBoundary.verified : Claims` gives the
affine curve argument and its application to the actual covariant
derivatives of a free basis. The conclusion
`CurveTest.Test t (Variation.matrix P.connection d e)` concerns all
maps into the function field of a smooth algebraic curve and all
algebraic places in `CurveTest.Trait`. At each place it produces a
full, finite logarithmic lattice whose residue is annihilated by a
product of rational linear factors.

**Inputs**

* [PeriodSpecializationModules](#periodspecializationmodules)
  supplies smooth products, unipotent nearby cycles and principal
  restrictions. The theorem also accepts the finite test for just
  the object at hand.
* `Boundary C` supplies an algebraic extension across the puncture
  of an affine curve with an étale coordinate. In `Across` the
  extension agrees by tensor pullback over the puncture. At the
  divisor it has a compatible rational graph specialization as in
  [PeriodSpecialization](#periodspecialization).

These are requirements on the **algebraic differential module**.
A comparison of local systems on a punctured curve alone would
allow irregular algebraic extensions. A specialization on just
the original affine chart would not cover its infinity.

**Proof**

1. [PeriodSpecializationTraits](#periodspecializationtraits)
   realizes the place in a smooth affine curve and spreads the
   generic map to the punctured chart, even if the original
   parameter functions have poles at the place.
2. `Admitted.models` constructs the module on the puncture by
   operations along the graph of that map. The assumed extension
   is an actual module localization by `weighted`.
3. `Across.interval` constructs the finite filtration from its
   graph V-filtration, including the rational annihilators and
   the shift of the lattice by the parameter.
4. `Intertwines.regular` extends a lattice by the span of its
   images. The scalar error in the Euler action vanishes modulo
   the parameter. This preserves the same rational factors.
5. `intertwines` checks the chain rule in the étale curve
   coordinate. `at_trait` and `test` transport the filtration
   result to the Euler operator in the given frame.

The operations are the differential-module part of the tests in
[Saito, *Mixed Hodge Modules*, §§3.27 and 4.1–4.2](https://ems.press/journals/prims/articles/3552).
Neither the construction of the full mixed Hodge module category
nor a realization theorem for geometric direct images is asserted.

</details>

<a name="periodspecializationcategory"></a>

<details>
<summary>Smooth strata in an algebraic specialization category · <code>PeriodSpecializationCategory</code></summary>

[Lean source](../PeriodSpecializationCategory.lean) · [Supporting files](../PeriodSpecializationCategory/)

`SharpPeriods.SpecializationCategory.verified : Claims` is the main
entry point. It applies to every object of an abelian category with
the affine operations below. The object on the ambient affine
variety may be singular. On any smooth stratum where its restriction
is a connection on a locally free sheaf of finite type, the result
gives regular singularity with rational exponents, including at
infinity, and definability of horizontally continued period relations.

**Exact inputs**

`Family` assigns a `Realization` to each smooth complex affine
coordinate ring. This consists of an abelian category, an additive
functor to modules preserving finite limits and colimits, and a
flat algebraic action of vector fields respected by the arrows.
`Operations` requires the following data.

1. Each object has fixed coherent order and finite weight filtrations.
2. The external product with a smooth affine factor and restriction
   to a principal open give objects with the corresponding algebraic
   tensor pullbacks.
3. Along a smooth principal equation with a normal derivative,
   `Diagram` provides a rational graph V-filtration compatible
   with those fixed filtrations. It identifies the two supported
   unipotent grades with the differential modules of objects on
   the hypersurface. The variation map is an arrow of the category.
4. An object on a punctured smooth affine curve with an étale
   parameter extends algebraically to the curve. Its specialization
   at the missing divisor follows from the preceding requirement.

These are the differential-module operations of the original
definition and basic properties in
[Saito, *Mixed Hodge Modules*, introduction, §§3.27 and 4.1–4.2](https://ems.press/journals/prims/articles/3552).
For the left-module convention and the Tate twist on the target
of variation see
[Saito, *A young person's guide to mixed Hodge modules*, (2.1.9) and §B.6](https://arxiv.org/pdf/1605.00435).
The filtrations, variation arrow, functor to modules and its exactness
are data of the category. No curve test, logarithmic lattice, monodromy
condition on a stratum, or general inverse-image operation is a field.

**Consequences**

* `Realization.ker` and `Realization.coker` use exactness of the
  functor. `Diagram.restriction` and `Diagram.supportedPart`
  compute the actual differential modules, by
  [the variation sequence](#periodspecializationexact).
* `Operations.pullback` gives tensor pullback along every affine
  map into an exact coordinate chart. It uses the graph
  factorization and imposes no finiteness on the ambient module.
* `Stratum` permits horizontal isomorphisms, arbitrary such
  pullbacks and taking the sections killed by a smooth principal
  equation. `Stratum.realized` proves membership in the essential
  image of the realization for every finite iteration.
* `Supported` requires this origin for the **actual affine
  differential modules** on a Zariski cover of a smooth scheme.
  `Supported.rational` gives the intrinsic algebraic curve test.
  `Supported.assemble` and `Supported.graph` apply the
  [scheme continuation theorem](#periodspecializationbundle).

This is a sufficient common fragment. It omits the perverse,
polarization and Hodge-theoretic data of Saito's full category.
Constructing a realization for a given geometric direct image
and identifying its horizontal sections with the required geometric
pairing are separate obligations. `Stratum` does not assert
commutation of arbitrary derived direct and inverse images.

</details>

<a name="periodspecializationbundle"></a>

<details>
<summary>Specialization of a scheme connection · <code>PeriodSpecializationBundle</code></summary>

[Lean source](../PeriodSpecializationBundle.lean) · [Supporting files](../PeriodSpecializationBundle/)

The entry point is `SharpPeriods.SpecializationBundle.verified : Claims`.
The input is a smooth complex scheme with a locally free sheaf of finite type
and an algebraic connection, as in
[PeriodAlgebraicBundle](comparison.md#periodalgebraicbundle).

* `moduleAt` takes the actual affine sections and covariant derivatives.
* `Locally` requires membership in a class with the
  [affine operations](#periodspecializationmodules)
  and [curve extension property](#periodspecializationboundary)
  on a covering by framed charts.
* `Covered` allows the class to vary with the chart and requires only the
  finite sequence of operations used by that chart.
* `Covered.rational` chooses a chart containing the scheme point
  of the generic curve map. This gives rational regularity of the
  intrinsic Euler action at every place of the curve, including
  places where the map does not extend to the original scheme.
* `Covered.frames`, `Covered.assemble` and `Covered.graph`
  apply the scheme continuation results to relations or single-valued
  graphs on finite semialgebraic pieces.

The hypothesis on the period relation is the horizontal branch
condition of `AlgebraicBundle.Locus`. The specialization argument
establishes the required regularity and rational exponents. Recognition
of a geometric period pairing as such a branch is a separate question.

</details>

<a name="periodspecializationstrata"></a>

<details>
<summary>Holonomic specialization on a finite partition · <code>PeriodSpecializationStrata</code></summary>

[Lean source](../PeriodSpecializationStrata.lean) · [Supporting files](../PeriodSpecializationStrata/)

`SharpPeriods.SpecializationStrata.verified : Claims` gives a simultaneous
partition of the spectrum of a smooth framed complex affine chart for
any finite list of objects admitting the
[categorical specialization operations](#periodspecializationcategory).
The holonomicity assumption is the usual dimension bound on a good
filtration on integral framed charts. The same proof applies under
the weaker generic freeness hypothesis `FreeLocus`.

* `partition` uses Noetherian induction on the defining ideal,
  splitting a reducible locus into disjoint pieces.
* `start` constructs an integral smooth affine chart with an exact
  coframe in every irreducible closed subset meeting the specified
  principal open. The generic point is smooth over the perfect base field.
* `Family.points` proves unique lifting of every point with values
  in any extension field through a unique chart of the partition.
* `decompose` applies the restriction operation and
  [generic freeness](#periodspecializationholonomic)
  simultaneously. It also works on any principal open in any closed subset.
* `Ordinary.systems` supplies a free differential module computing
  each tensor pullback and satisfying the full algebraic curve test.
  `Ordinary.test` proves it for every horizontal realization in
  every coordinate system and every basis.

This is a finite disjoint partition by smooth locally closed affines.
No Whitney conditions or frontier conditions are imposed. The restriction
is the tensor pullback of the differential module. Comparison with
arbitrary derived pullbacks, and identification of a section with a
geometric period, require separate arguments.

</details>

## Logarithmic lattices and Betti transport

Start with the [disc equation](#periodboundarydisc) for the sign convention on rows and columns. Choose a residue interval for the [Deligne lattice](#periodboundarylattice), then compare the residue on a unipotent cover with [transport on relative cohomology](#periodboundarytransport).

<a name="periodboundaryregular"></a>

<details>
<summary>From algebraic curves to all meromorphic discs · <code>PeriodBoundaryRegular</code></summary>

[Lean source](../PeriodBoundaryRegular.lean) · [Supporting files](../PeriodBoundaryRegular/)

`SharpPeriods.BoundaryRegular.verified : Claims` starts with a matrix
one-form on a finite-type complex algebra and the algebraic curve
condition `CurveTest.Test`. Along **every** point over the field of
convergent meromorphic germs it proves rational regular singularity.
The point may approach infinity or run entirely inside a singular
locus. For an analytic punctured-disc representative, the result
gives actual fundamental solutions, quasi-unipotent monodromy, and
charts for the Deligne lattice from
[PeriodBoundaryLattice](#periodboundarylattice).
No algebraic equation for the input disc is required.

* [Gauge](../PeriodBoundaryRegular/Gauge.lean) derives a residue annihilator of degree $r$
  on *every* stable full finite lattice for a rational regular
  equation of rank $r$. It compares their analytic monodromies
  by invertible meromorphic gauge transformations.
* [Hull](../PeriodBoundaryRegular/Hull.lean) takes the smallest stable lattice containing
  $O^r$. Initial segments of the annihilator applied to standard
  vectors generate it, first modulo the uniformizer and then over
  $O$. If the Euler coefficient has pole order at most $m$,
  this lattice lies inside $t^{-mr}O^r$. Changing the coefficient
  by an element of $t^{mr+1}\operatorname{Mat}_r(O)$ preserves
  rational regularity in both directions. In the regular case the
  two hulls and the induced residue on them agree.
* [Adic](../PeriodBoundaryRegular/Adic.lean) controls arbitrary normalized lattices as the
  matrix coefficients converge in the $t$-adic topology.
* [Theorem](../PeriodBoundaryRegular/Theorem.lean) strengthens the perturbation of
  [PeriodRelativeBettiDisc](comparison.md#periodrelativebettidisc)
  to arbitrarily high order. Passing first to the image algebra and
  then to a nonempty standard smooth open preserves every equation
  vanishing on the original germ. The approximating algebraic arcs
  converge on every regular function. The Euler derivative preserves
  approximation order. The finite jet theorem transfers regularity
  from an algebraic arc to the original point.

The explicit exponent $mr+1$ concerns the hull containing the
standard frame. The local constancy statement for an arbitrary
normalized lattice uses its own comparison with the standard lattice.

</details>

<a name="periodboundarydisc"></a>

<details>
<summary>The logarithmic frame of a disc equation · <code>PeriodBoundaryDisc</code></summary>

[Lean source](../PeriodBoundaryDisc.lean) · [Supporting files](../PeriodBoundaryDisc/)

`SharpPeriods.BoundaryDisc.verified : Claims` collects the results.
They concern a genuine invertible fundamental solution $Y(w)$
on $\operatorname{Re} w\lt c$ with $z=\exp w$ and
$Y(w+2\pi i)=Y(w)M$. The original equation is
$\partial_w Y=A(\exp w)Y$. The development includes rank zero.

[Deck](../PeriodBoundaryDisc/Deck.lean) identifies the unique nilpotent $B$ with
$\exp(2\pi i B)=M$ as $(2\pi i)^{-1}\log M$, when $M$ is
unipotent. The matrix $U(z)=Y(w)\exp(-w B)$ descends to the
punctured disc, is invertible and analytic there, and satisfies
$z U'=A U-U B$. If $A$ is continuous at the origin, a
sufficiently large integral power of $z$ times $U$ is bounded.
The proof uses a radial energy estimate and Riemann's removable
singularity theorem.

[Theorem](../PeriodBoundaryDisc/Theorem.lean) allows a meromorphic change of frame
before applying the estimate. `controlled_of_frame` constructs
this change from a full stable lattice on a curve. Along each
algebraic meromorphic arc of a system satisfying `CurveTest.Test`,
some finite power substitution makes the monodromy unipotent.
Every such substitution works. Further substitution $z\mapsto z^k$
scales the residue by $k$ and pulls back the single-valued frame
exactly. No boundedness of $Y$ is assumed.

This group treats unipotent monodromy, including after ramification.
The sign convention is that the connection acts on row sections by
$z\partial_z+(\cdot)A$. The monodromy on horizontal rows is
contragredient to the deck action on the columns of $Y$.

</details>

<a name="periodboundarylattice"></a>

<details>
<summary>Normalized Deligne extension on a disc · <code>PeriodBoundaryLattice</code></summary>

[Lean source](../PeriodBoundaryLattice.lean) · [Supporting files](../PeriodBoundaryLattice/)

The assembled statement is `SharpPeriods.BoundaryLattice.verified : Claims`.
Write $O$ for convergent holomorphic germs at zero, $K$ for their
fraction field and $t$ for the coordinate. Allowed residue eigenvalues
lie in a subset $S$ of the rationals. One can take
$[a,a+1)$ or $(a,a+1]$ for any rational $a$. In the unipotent case
one can use $`\{0\}`$.

* [Uniqueness](../PeriodBoundaryLattice/Uniqueness.lean) works with a general Euler operator.
  A `Normal` lattice is finite, full after inverting the parameter,
  stable under the operator and annihilated modulo the parameter by
  a product of linear factors with roots in $S$. When positive
  integral translates of $S$ are disjoint from $S$, multiplying by
  a power of the parameter separates the two sets of exponents. This
  proves uniqueness and preservation under horizontal maps.
  Specialization of these maps is faithful by Krull intersection.
* [Connection](../PeriodBoundaryLattice/Connection.lean) identifies the induced residue on
  the convergent-germ lattice with right multiplication by the matrix
  at zero. It gives the free coordinates, basis and transformation law.
* [Meromorphic](../PeriodBoundaryLattice/Meromorphic.lean) specializes the results to a disc
  solution from [PeriodBoundaryDisc](#periodboundarydisc).
  A `Chart` has constant normalized residue $B$ and meromorphic
  matrix $U=Y(w)\exp(-w B)$. Its lattice is
  $`\{v\in K^r:vU\in O^r\}`$, with basis the rows of $U^{-1}$.
  Horizontal meromorphic morphisms between two such frames become
  constant matrices intertwining their residues, also for unequal ranks.
* [Spectrum](../PeriodBoundaryLattice/Spectrum.lean) proves that the factor criterion is exactly
  the eigenvalue condition. Spectral interpolation selects $B$ as
  a polynomial in the actual deck matrix. Faithfulness proves uniqueness
  even among residues not given as polynomials.
* [Theorem](../PeriodBoundaryLattice/Theorem.lean) gives the original coefficient as a meromorphic
  germ and constructs charts along every algebraic meromorphic arc
  of a system satisfying `CurveTest.Test`. It works on the original
  disc with normalized rational exponents and on every unipotent
  power cover with nilpotent residue.

The lattice is an actual free module over the analytic local ring.
Freeness of its two successive filtration quotients is a further
condition, tested in [PeriodBoundaryFlag](#periodboundaryflag).

</details>

<a name="periodboundarycyclic"></a>

<details>
<summary>Cyclic descent of the Deligne extension · <code>PeriodBoundaryCyclic</code></summary>

[Lean source](../PeriodBoundaryCyclic.lean) · [Supporting files](../PeriodBoundaryCyclic/)

`SharpPeriods.BoundaryCyclic.verified : SharpPeriods.BoundaryCyclic.Claims` is the closed target. The ring `O` consists of convergent complex analytic germs at zero. Its fraction field `K` consists of the meromorphic germs. The connection on rows is $v\mapsto \theta v+vA$, with $\theta=z\partial_z$.

Suppose $P$ is a normalized lattice of nilpotent residue after the degree $e\gt 0$ power cover. Then `down e j P` consists of the meromorphic rows $x$ for which $z^{-j}x(z^e)\in P$. It is the unique Deligne lattice for the exponent interval $[a,a+1)$ when $j=\lceil ea\rceil$, or $(a,a+1]$ when $j=\lfloor ea\rfloor+1$. Here $a$ is rational. The operators are on sections, so the exponents are residues of the connection.

* `Invariant` proves holomorphic and meromorphic descent via local power roots and the removable singularity theorem.
* `Characters` constructs all cyclic character projections. Uniqueness of the normalized lattice implies rotation invariance. Each projection preserves this lattice and all pulled subspaces.
* `Descent` proves finite generation, fullness, stability, the residue exponents and the formula after a complete cycle of shifts.
* `Theorem` translates freeness of all double grades into distributivity of intersection with the lattice over sums of steps. Projecting the two terms of a decomposition proves descent. Summing over characters proves the converse.

On a single punctured disc, `all` identifies the ramified freeness test with freeness on every left-closed normalized extension. `finite_test` needs only the shifts $j=0,\ldots,e-1$ for a known unipotent cover. `interval` also gives every right-closed extension. No equality between the test on one arbitrarily chosen interval and the ramified test on a single disc is required.

</details>

<a name="periodboundarytransport"></a>

<details>
<summary>The residue and the actual transport on relative cohomology · <code>PeriodBoundaryTransport</code></summary>

[Lean source](../PeriodBoundaryTransport.lean) · [Supporting files](../PeriodBoundaryTransport/)

`SharpPeriods.BoundaryTransport.verified` realizes the logarithmic fundamental solution along a meromorphic germ as a flat frame of the pullback of the relative Betti system. Local uniqueness of the horizontal differential equation identifies its columns with the solutions in algebraic bundle charts. A sufficiently small disc admits this construction. The rank-dependent exponent from `RelativeBetti.Monodromy` always gives a power cover with nilpotent residue.

`horizontal` identifies rows with cohomology. A positive turn acts by the deck matrix on cycles. On cohomology it acts by right multiplication by the inverse matrix. In a normalized logarithmic chart over a cover of degree `e`, the weight spaces are constant, unchanged under the untwisting exponential and equal to their holomorphic limits.

For a nilpotent residue `B` the normalized logarithm of positive transport on cohomology corresponds to right multiplication by `−(2πi/e)B`. `relative_iff` identifies every relative monodromy filtration for `B` and the limiting weight spaces with the transported complexification of the rational filtration. Existence, or equivalently unique existence, on this boundary fiber is exactly `AdmissibleBetti.All` on the whole original disc. A sufficiently small lifted generator suffices. This comparison does not assume existence of the relative monodromy filtration.

</details>

<a name="periodboundaryresidue"></a>

<details>
<summary>Variable logarithmic gauges · <code>PeriodBoundaryResidue</code></summary>

[Lean source](../PeriodBoundaryResidue.lean) · [Supporting files](../PeriodBoundaryResidue/)

`SharpPeriods.BoundaryResidue.verified` proves `Claims` on every meromorphic curve of every accepted realization. `Frame` describes an invertible meromorphic gauge after any positive power covering. In that gauge the Euler connection matrix is holomorphic and its value at zero is nilpotent.

* `Gauge` computes C1 from the joint ranks of the specialized subspaces. C2 is the existence of the unique relative filtration for the value of the Euler matrix at zero acting on the specialized weights.
* `Theorem` constructs a normalized analytic unipotent chart on exactly the indicated cover, for every fundamental solution. Comparison through the common Deligne lattice identifies the limit of every specified flag. Transport to actual relative cohomology identifies its monodromy logarithm with $-2\pi i/e$ times the residual matrix, where $e$ is the covering degree.

The logarithmic matrix may vary along the disc. Beyond the meromorphic gauge equation, the hypotheses on it concern holomorphicity and nilpotence at zero. Both the analytic comparison and the boundary criterion are consequences.

</details>

## Freeness and relative monodromy

[C1 and C2](#periodboundarymixed) test two different properties. C1 asks for free Hodge grades on the weight grades of the extended lattice after unipotent base change. C2 asks for the relative monodromy filtration on the rational stalk. The [rank-two example](#periodboundaryflag) shows how C1 can fail even when both lines extend.

<a name="periodboundarymixed"></a>

<details>
<summary>Boundary flags for a smooth mixed realization · <code>PeriodBoundaryMixed</code></summary>

[Lean source](../PeriodBoundaryMixed.lean) · [Supporting files](../PeriodBoundaryMixed/)

`SharpPeriods.BoundaryMixed.verified` applies to any `PerverseMorphisms.Flags` on a regular realization of the rational relative direct image. It also applies to an accepted `MixedFlags.System`. The Betti flags are the specified flags throughout. Their local generators come from algebraic sections on actual bundle charts. Exhaustiveness and uniform bounds on the Hodge indices follow from purity on each weight grade.

A meromorphic punctured disc has an affine frame near the puncture. A logarithmic fundamental solution exists on every sufficiently small disc, with quasi-unipotent deck matrix. The theorem supplies normalized logarithmic charts and a power cover with nilpotent residue. The filtration steps in these charts extend as holomorphic subbundles. Their unique central fibers are computed by intersecting the meromorphic subspaces with the logarithmic lattice and reducing at the origin.

`Free` asks for free successive Hodge grades on every weight grade of this lattice. It is equivalent to a holomorphic basis adapted to the two actual flags, and to absence of any jump in the dimensions of their intersections. `C1` tests this condition on a unipotent cover for every chart describing the disc. The result is independent of the unipotent power chosen. `C2` tests relative monodromy on the rational stalk along every loop, using `AdmissibleBetti.All`. `Both` means that every meromorphic disc passes both tests.

The first condition on all meromorphic discs is equivalent to the algebraic curve test on every chart. One effective weight suffices for both conditions without any boundary hypothesis. These results describe the tests of a supplied smooth realization. They do not assert that every mixed filtration passes them.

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

Let $R$ be a discrete valuation ring with fraction field $K$ and
residue field $k$. For each subspace $L\subseteq K^r$,
`lattice R L` is $L\cap R^r$. Its quotient in $R^r$ is free and its
generic fiber is $L$. These two properties characterize it uniquely.
`Place.limit` is its image under reduction to $k^r$.

For bounded exhaustive decreasing Hodge steps $F^p$ and increasing
weight steps $W_i$, `C1` means freeness of every
$\operatorname{Gr}_F^p\operatorname{Gr}^W_i$ on the extended lattice.
`criteria` proves the following equivalent tests.

* Every intersection $F^p\cap W_i$ has the same dimension in the
  generic fiber as the intersection of the two limits.
* Specialization commutes with all these intersections.
* Every sum of extended steps is saturated.
* Each weight step admits an integral projection preserving all Hodge steps.
* A single integral basis is adapted to both filtrations.

[Grades](../PeriodBoundaryFlag/Grades.lean) uses induction through the successive quotients.
[Reduction](../PeriodBoundaryFlag/Reduction.lean) and [Fraction](../PeriodBoundaryFlag/Fraction.lean) compare
dimensions by evaluating bases. [Bases](../PeriodBoundaryFlag/Bases.lean) constructs a
simultaneous basis by successive complements inside the intersections.
[Ramification](../PeriodBoundaryFlag/Ramification.lean) and [Comparison](../PeriodBoundaryFlag/Comparison.lean)
prove invariance under a local change of discrete valuation rings
with the same residue field and under an invertible integral change
of frame.

The test always succeeds for a single weight or a splitting by
regular projections preserving the Hodge steps. For two complementary
generic subspaces, `extension_iff` tests whether the projection
along one onto the other preserves the integral lattice. In rank two
take the weight line $(1,0)$ and Hodge line $(a,1)$. Then `graph_iff`
says precisely $a\in R$. A pole gives a failure even though each
line extends individually. This example concerns filtrations alone.

</details>

<a name="periodboundaryspaces"></a>

<details>
<summary>Extending meromorphic subspaces · <code>PeriodBoundarySpaces</code></summary>

[Lean source](../PeriodBoundarySpaces.lean) · [Supporting files](../PeriodBoundarySpaces/)

`SharpPeriods.BoundarySpaces.verified` connects vector spaces over the field of convergent meromorphic germs to actual complex fibers. `Realizes L V` means that finitely many meromorphic vectors span `L` and, on a sufficiently small punctured disc, span the varying subspace `V`. The comparison detects equality and inclusion and commutes with sums, intersections, meromorphic matrix multiplication, and substitution of a nonconstant holomorphic parameter fixing zero.

Each such family extends by a holomorphic frame independent at the origin. Any other extension by such a frame has the same central fiber, obtained by intersecting `L` with the holomorphic lattice and reducing at zero. This gives the same family of subspaces on a neighborhood of zero.

For bounded exhaustive filtrations `F` and `W` in a chosen meromorphic frame, freeness of the double grades is equivalent both to an analytic basis adapted to both filtrations at the germ and to the absence of any upward jump of the dimensions of `F p ⊓ W i`. These tests compare actual subspaces on the punctured disc to their individual holomorphic limits. The subspaces need not be horizontal.

</details>

<a name="periodboundarypull"></a>

<details>
<summary>Freeness on ramified discs · <code>PeriodBoundaryPull</code></summary>

[Lean source](../PeriodBoundaryPull.lean) · [Supporting files](../PeriodBoundaryPull/)

`SharpPeriods.BoundaryPull.verified : Claims` connects
[Deligne lattices](#periodboundarylattice) and the
[double quotient test](#periodboundaryflag).
For increasing $W$ and decreasing $F$ on a meromorphic vector
space, `Strict P F W` takes the intersections of the two filtrations
with the actual holomorphic lattice $P$ and requires freeness of
every $\operatorname{Gr}^p_F\operatorname{Gr}^W_i P$.

[Parameter](../PeriodBoundaryPull/Parameter.lean) constructs maps on convergent
holomorphic and meromorphic germs for every nonconstant holomorphic
substitution $z\mapsto p(z)$ through zero. It computes the pullback
matrix of the connection, including the factor $zp'/p$. This
factor is regular and its value at zero is the multiplicity of $p$.

[Comparison](../PeriodBoundaryPull/Comparison.lean) compares `Strict` with the basis test,
shows invariance under horizontal changes of presentation, and
identifies the existence of a nilpotent-residue lattice on a power
cover with unipotence of the corresponding power of the actual deck
transformation.

[Theorem](../PeriodBoundaryPull/Theorem.lean) defines `Covered` by testing `Strict` on a
power cover with nilpotent residue. Given rational regularity,
such covers exist, all give the same answer, and the answer survives
any nonconstant holomorphic substitution through zero. To compare
the two orders of a power cover and a substitution, the proof takes
a local holomorphic root of the unit in $p(z)=z^m u(z)$.
Single weights, nested steps and mixed filtrations split by
horizontal Hodge-preserving projections pass the test.

A pullback without re-normalization preserves the nilpotent
lattice. For general rational exponents `Change.normalized` checks
that the newly scaled exponents still lie in the desired set.
The results distinguish a test on a specific original lattice from
the test on unipotent covers.

</details>

<a name="periodboundaryextension"></a>

<details>
<summary>Testing mixed boundary behavior on the original disc · <code>PeriodBoundaryExtension</code></summary>

[Lean source](../PeriodBoundaryExtension.lean) · [Supporting files](../PeriodBoundaryExtension/)

The closed target is `SharpPeriods.BoundaryExtension.verified : SharpPeriods.BoundaryExtension.Claims`. Fix a regular realization of the relative Betti system and accepted Hodge and weight flags. The statement also specializes to `PerverseMorphisms.Flags`.

* `Window` allows either $[a,a+1)$ or $(a,a+1]$ for rational $a$. Every window supplies a unique local logarithmic chart in the chosen fundamental solution. The actual Hodge and weight steps always extend individually as holomorphic subbundles by `BoundaryMixed.disc_result`.
* `on_disc` says that on one arc C1 is equivalent to constancy at zero of all Hodge–weight intersection dimensions on all left-closed shifted extensions on the original disc. Degree one means $z\mapsto z^1$. If C1 holds, all windows on the original disc and on every power cover have a joint adapted holomorphic basis. On any unipotent cover a single window containing zero suffices.
* `every` and `both` quantify over all meromorphic discs. Then one fixed window containing zero, such as $[0,1)$ or $(-1,0]$, suffices. `Result.finite` gives the same universal condition using `BoundaryTesting.FiniteTest` on unipotent algebraic arcs of any regular realization of the same specified flags. The freeness and relative monodromy checks are finite on each such arc. There can be infinitely many arcs.

These results compare interval conventions and tests for the specified smooth mixed data. They impose no unconditional freeness claim on arbitrary mixed extensions.

</details>

<a name="periodboundaryconnection"></a>

<details>
<summary>Logarithmic transversality of the given Hodge filtration · <code>PeriodBoundaryConnection</code></summary>

[Lean source](../PeriodBoundaryConnection.lean) · [Supporting files](../PeriodBoundaryConnection/)

`SharpPeriods.BoundaryConnection.verified : SharpPeriods.BoundaryConnection.Claims` treats every meromorphic field point and every local logarithmic chart of the specified mixed realization.

* `Griffiths` contracts the actual algebraic connection against the Euler derivation on germs. Algebraic Griffiths transversality for the Hodge spaces and horizontality of the rational weight spaces extend to their meromorphic spans. The pullback and gauge equations then give transversality on the saturated holomorphic extensions. Reduction at zero shows that right multiplication by the residue lowers the limiting Hodge filtration by at most one and preserves the weight filtration.
* `Theorem` computes the action of a $1/e$ turn on the logarithmic frame of a degree $e$ cover. If $M$ is the deck matrix of the initial solution and $B$ the normalized residue, this action is right multiplication by $M\exp(-2\pi iB/e)$. For a nonresonant normalization, its $e$-th power is one, and it commutes with $B$. Rotation near zero and uniqueness of the analytic limits prove that it preserves both limit flags. For a nilpotent residue it also preserves any relative monodromy filtration.

Logarithmic transversality and finite-order symmetry do not require the double grades to be free. The claims concern the specified limiting flags and do not assert that they constitute a limiting mixed Hodge structure.

</details>

<a name="periodboundaryindex"></a>

<details>
<summary>Independence of the weight list · <code>PeriodBoundaryIndex</code></summary>

[Lean source](../PeriodBoundaryIndex.lean) · [Supporting files](../PeriodBoundaryIndex/)

`SharpPeriods.BoundaryIndex.verified : SharpPeriods.BoundaryIndex.Claims` compares finite presentations of an increasing weight filtration with strictly increasing integer centers. They may have different lengths, Hodge depths and zero graded pieces. What is fixed is the entire integer filtration.

`Levels` recovers a step and its predecessor from the integer level at a center and one below it. Any center missing from a second presentation contributes a zero grade. As a result the relative monodromy property of every proposed filtration is equivalent for both presentations, for any operator over a commutative ring.

`Theorem` applies this to accepted mixed systems of one algebraic pair with a regular perverse realization. If the integer weight and Hodge filtrations agree on all fibers, both tests agree on every meromorphic punctured disc. For the first test the intersection ranks agree in the logarithmic extension. For the second test the rational property on every actual loop is compared via complexification. The comparison also gives equivalence of the global two-test condition.

</details>

<a name="periodboundaryinvariance"></a>

<details>
<summary>Intrinsic tests on one boundary fiber · <code>PeriodBoundaryInvariance</code></summary>

[Lean source](../PeriodBoundaryInvariance.lean) · [Supporting files](../PeriodBoundaryInvariance/)

`SharpPeriods.BoundaryInvariance.verified` gives the two boundary tests on a single Deligne extension of any regular realization of the same relative Betti system with the same flags. A suitable local chart always exists, with the power of the cover bounded in terms of the rank. `local_iff` compares an arbitrary such chart with the intrinsic condition `BoundaryMixed.Passes`.

The proof derives a unique constant change of horizontal frame from uniqueness of local sections in the Betti system. It intertwines the deck matrices, their normalized logarithms and the untwisting exponentials. Thus it takes the actual filtrations and their holomorphic limits to the corresponding filtrations in the other presentation. The result does not identify mixed structures having different Betti flags.

Shrinking the disc, passing to a power cover or composing with any nonconstant holomorphic germ fixing zero preserves the two tests. A holomorphic disc through a locally closed immersion that visits the stratum arbitrarily close to the puncture has a unique meromorphic lift after shrinking. The resulting boundary condition `AtGerm` can be tested on any such lift. This includes locally closed strata in compactifications without requiring one particular compactification.

</details>

## Disc specialization and duality

Use the [left-module indexing convention](#periodboundaryv) to locate the [monodromy eigenspaces](#periodboundarycycles) in the specialization grades. Then follow the two tests through intermediate extension and [duality](#periodboundarydualweights).

<a name="periodboundaryv"></a>

<details>
<summary>Rational specialization on a meromorphic disc · <code>PeriodBoundaryV</code></summary>

[Lean source](../PeriodBoundaryV.lean) · [Supporting files](../PeriodBoundaryV/)

The closed certificate is `SharpPeriods.BoundaryV.verified : SharpPeriods.BoundaryV.Claims`. The input is the meromorphic Euler matrix of an analytic connection. `Nearby.Regular` means that a finite full lattice is stable under the Euler connection and a product of linear factors with rational roots annihilates its residue. This combines regular singularity with rational exponents.

* `Filtration` constructs the specialization filtration by cyclic descent from a unipotent cover. A `Grid` gives finite full decreasing steps, exact period one under multiplication by $t$, Euler stability and nilpotence after subtracting the prescribed exponent on each grade. The stepped filtration is unique, even when the denominators differ. Its existence is equivalent to `Nearby.Regular`. The theorem proves exhaustiveness, separation, the differential shift and the exact formulas for $V^\alpha$ and $V^{\gt \alpha}$. The definitions `V` and `higher` take the bottom value outside the specializable case.
* `Grades` proves strictness of every horizontal meromorphic matrix between two such connections. It constructs finite-dimensional complex vector spaces $\operatorname{Gr}^\alpha_V=V^\alpha/V^{\gt \alpha}$ and their nilpotent endomorphisms $N_\alpha=\partial_t t-\alpha$.
* `Theorem` constructs multiplication by $t$ from grade $\alpha$ to grade $\alpha+1$ and the reverse differentiation arrow. Their composites are $N+\alpha$ on the respective spaces. Multiplication is always bijective here. Differentiation is bijective if $\alpha\ne0$.

The indices follow the left-module convention $\partial_t t-\alpha$. The corresponding Euler residue windows are $[\alpha-1,\alpha)$ and $(\alpha-1,\alpha]$. This certificate treats the full localized meromorphic module.

</details>

<a name="periodboundaryeigen"></a>

<details>
<summary>Specialization grades and the ramified central fiber · <code>PeriodBoundaryEigen</code></summary>

[Lean source](../PeriodBoundaryEigen.lean) · [Supporting files](../PeriodBoundaryEigen/)

`SharpPeriods.BoundaryEigen.verified : SharpPeriods.BoundaryEigen.Claims` is the closed target. Use the full meromorphic $V$-filtration in [PeriodBoundaryV](#periodboundaryv).

* `Characters` takes the grade at $\alpha=1+j/e$ to the fiber at zero of the nilpotent lattice on a degree $e$ cover. It uses $v\mapsto t^{-j}v(t^e)$. The reverse map uses the corresponding character projection and descent to a meromorphic germ. Their composite on the grade is the identity. Summing the opposite composites over $0\lt \alpha\le1$ reconstructs the covered central fiber.
* `Fiber` identifies the nilpotent endomorphism of the grade with the covered Euler residue divided by $e$. Both maps respect every subspace of the original meromorphic space, with its induced filtrations. A gauge gives an isomorphism from the covered lattice modulo the parameter to its central coordinate space. The identification respects subspace limits and the logarithmic operator.
* `Theorem` proves that freeness of the double grades after a unipotent cover is equivalent to commutation of the Hodge–weight intersection with specialization in $0\lt \alpha\le1$. The same compatibility then holds on all grades.

Explicitly, let $I_\alpha(L)$ be the image of $V^\alpha\cap L$ in $V^\alpha/V^{\gt \alpha}$. The test is $I_\alpha(F^p\cap W_i)=I_\alpha(F^p)\cap I_\alpha(W_i)$.

</details>

<a name="periodboundarycycles"></a>

<details>
<summary>The actual nearby monodromy eigenspaces · <code>PeriodBoundaryCycles</code></summary>

[Lean source](../PeriodBoundaryCycles.lean) · [Supporting files](../PeriodBoundaryCycles/)

`SharpPeriods.BoundaryCycles.verified : SharpPeriods.BoundaryCycles.Claims` compares the rational $V$-grades of the localized connection with the nearby cohomology of the specified smooth realization. The indexing and logarithm sign agree with the left-module convention in [Saito, Appendix B.6](https://arxiv.org/pdf/1605.00435).

* `Phase` computes the character of a meromorphic section under a fractional turn, reduces it in the logarithmic gauge and compares generalized eigenspaces under inverse transport.
* `Betti` identifies the image of every supported grade with the entire generalized eigenspace. Reconstruction on the covered central fiber and independence of distinct generalized eigenspaces prove surjectivity. For $0\lt \alpha\le1$, `comparison` gives an isomorphism onto the $\exp(-2\pi i\alpha)$ generalized eigenspace of the actual cohomology loop. The isomorphism matches the normalized logarithm, the untwisted limiting Hodge spaces, the weight filtration and the relative filtration when it exists. It includes the zero-dimensional case.
* `Theorem` replaces a cover chosen for each arc with `RelativeBetti.Monodromy.exponent r`, the common multiple determined by the integral system in rank $r$. The nilpotent operator on each grade has $r$-th power zero. `Test` uses finitely many indices, the finite set of Hodge levels `BoundaryTesting.slots`, and the relative monodromy inclusions for powers $1\le j\lt r$. `detect` gives the universal mixed tests if and only if these tests pass on all algebraic arcs. This bounds the number of tests on each arc.

The target is a comparison of finite-dimensional nearby spaces on a disc. It does not construct a perverse nearby-cycles functor on arbitrary singular bases.

</details>

<a name="periodboundarynearby"></a>

<details>
<summary>The two boundary tests on the nearby specialization grades · <code>PeriodBoundaryNearby</code></summary>

[Lean source](../PeriodBoundaryNearby.lean) · [Supporting files](../PeriodBoundaryNearby/)

The closed target is `SharpPeriods.BoundaryNearby.verified : SharpPeriods.BoundaryNearby.Claims`. It treats the specified smooth mixed flags on a regular realization of relative Betti cohomology, including the flags supplied as algebraic filtrations of the left module.

* `Pieces` proves that the relative monodromy test passes to the graded summands and can be recovered by summation. It uses naturality of each obstruction in the recursive linear criterion, without a hypothesis of strict splitting for the Hodge filtration.
* `Transport` proves separate equivalences with C1 and C2 on each meromorphic disc. `atBetti` injects each supported grade into the actual nearby cohomology. Its intertwining factor from the left-module operator $N_\alpha=\partial_t t-\alpha$ to the normalized logarithm of cohomology monodromy is $-2\pi i$. Pulling back the actual weights and, when it exists, the rational relative filtration gives the induced weights and the relative filtration on this grade. The Hodge steps correspond to the limiting Hodge spaces in the untwisted frame.
* `Theorem` proves that both tests on one disc mean exactly that on every grade $0\lt \alpha\le1$ the joint Hodge–weight step commutes with specialization and the relative filtration of $N_\alpha$ exists uniquely. The nilpotent operator always lowers the Hodge filtration by at most one. Given a degree $e$ unipotent cover there are only $e$ grades to check, including zero-dimensional grades. The same two properties then hold at every rational index. Testing all algebraic arcs in one regular realization is equivalent to the universal tests in any centered Deligne convention on another realization of the same flags.

This comparison uses the induced weight filtration on the graded space and the specified weight centers of the variation. It does not claim that every such variation passes the tests or construct Hodge modules on a compactification.

</details>

<a name="periodboundaryminimal"></a>

<details>
<summary>Intermediate extension on the disc · <code>PeriodBoundaryMinimal</code></summary>

[Lean source](../PeriodBoundaryMinimal.lean) · [Supporting files](../PeriodBoundaryMinimal/)

The closed target `SharpPeriods.BoundaryMinimal.verified` proves `Claims` for every rationally specializable meromorphic system on a convergent complex curve germ. The coefficient ring is the actual local ring of holomorphic germs. The differential operator is the ordinary normal derivative of the meromorphic connection.

* `Support` proves existence of the exact V-order of every nonzero section. Differentiation lowers this order by one except at index one. A descending induction over the discrete rational steps shows that every differential submodule with full localization contains $V^{\gt 0}$, and that $V^0$ generates the entire localization.
* `Generation` proves the Leibniz identity and describes differential generation from a decreasing filtration by iterated differentiation. It proves functoriality under any horizontal meromorphic map.
* `Theorem` characterizes the submodule generated by $V^{\gt 0}$ as the unique full differential submodule with no nonzero quotient supported at the origin. There are no nonzero supported submodules in the localization. These are the local intermediate extension properties. Its exceptional grade is the image of $\partial_t$ from grade one. Multiplication by $t$ identifies it with the image of the normalized nilpotent Euler operator on grade one. All full differential submodules in the localization are classified by subspaces of $\operatorname{Gr}_V^0$ containing that derivative image.

The classification concerns extensions inside the localization. Extensions containing nonzero subobjects supported at the origin are outside its scope. The convention for left modules is $\partial_t t-\alpha$ on grade $\alpha$. See [Saito, A young person's guide to mixed Hodge modules, Appendix B](https://arxiv.org/pdf/1605.00435).

</details>

<a name="periodboundaryfiltered"></a>

<details>
<summary>Filtered extensions of a connection on the disc · <code>PeriodBoundaryFiltered</code></summary>

[Lean source](../PeriodBoundaryFiltered.lean) · [Supporting files](../PeriodBoundaryFiltered/)

`SharpPeriods.BoundaryFiltered.verified` proves `Claims`. The general input is a rationally specializable meromorphic connection on a convergent disc germ and a bounded decreasing exhaustive Hodge filtration satisfying Griffiths transversality. The geometric statement constructs these inputs from every accepted realization and every meromorphic disc of a smooth base chart.

* `Generation` starts from the intersections of the meromorphic Hodge steps with $V^0$ or $V^{\gt 0}$. It closes the resulting decreasing filtration under ordinary differentiation of degree $-1$. If $F^b=0$, derivatives up to order $n$ suffice at step $p$ whenever $b\le p+n+1$. The result is a good filtration of the localization or the intermediate extension. Inverting the coordinate recovers every original step.
* `Strict` proves the initial-lattice identity and the filtered isomorphism by the normal coordinate on the positive steps, including zero for the localization. On negative grades the normal derivative gives the strict shifted isomorphism. On grade zero of the intermediate extension this derivative is strictly onto. These properties uniquely determine the filtration.
* `Theorem` proves functoriality and compares the exceptional grade of the intermediate extension with the actual unipotent nearby Betti space. Under multiplication by the coordinate and the identification from [`PeriodBoundaryCycles`](#periodboundarycycles), its $F^p$ is exactly the image of $F^{p+1}$ under the logarithm of unipotent cohomology monodromy. This is independent of the nonzero scalar in the logarithm convention.

The constructions concern filtered differential modules on a smooth curve germ. They do not supply a mixed Hodge module structure on an open direct image or assert admissibility of arbitrary mixed flags. See [Saito, A young person's guide to mixed Hodge modules](https://arxiv.org/pdf/1605.00435) for the left-module conventions and the open extension formulas.

</details>

<a name="periodboundarycompatibility"></a>

<details>
<summary>Three filtrations at a puncture · <code>PeriodBoundaryCompatibility</code></summary>

[Lean source](../PeriodBoundaryCompatibility.lean) · [Supporting files](../PeriodBoundaryCompatibility/)

The closed target is `SharpPeriods.BoundaryCompatibility.verified` of type `Claims`. It applies to both filtered extensions constructed in [`PeriodBoundaryFiltered`](#periodboundaryfiltered). The third filtration is the restriction of the original flat weight spaces to the chosen differential extension.

* `Joint` proves that the boundary freeness test gives simultaneous Hodge and weight lifts of every specialized class. It includes the exceptional index zero of the intermediate extension. At negative indices, the normal derivative propagates the joint lifting property.
* `Exact` proves that compatibility of all the specialization maps is equivalent to distributivity with respect to V-steps. For each triple of submodules a relation with zero sum decomposes into differences of elements of the three pairwise intersections. The kernel of that latter presentation is the diagonal triple intersection. This is the subobject compatibility criterion of [Saito, Appendix C](https://arxiv.org/pdf/1605.00435).
* `Theorem` shows that in the localization filtered generation commutes with restriction to any original weight step when C1 holds. In the intermediate extension it does so exactly when the nilpotent image on grade one satisfies

  $$N(F^{p+1}\cap W_i)=N(F^{p+1})\cap W_i$$

  for all $p$. Here the flags denote the nearby flags. The equivalence isolates the obstruction at the exceptional grade.

For every accepted realization and every represented meromorphic disc, C1 is equivalent to the three-submodule exactness test on either extension. Adding the unique relative monodromy filtration on each V-grade gives the two boundary tests together. To detect them on the whole base it suffices to test algebraic arcs. This argument uses the original horizontal weights and does not construct the shifted mixed Hodge weights of an open direct image.

</details>

<a name="periodboundarydual"></a>

<details>
<summary>Duality for meromorphic connections · <code>PeriodBoundaryDual</code></summary>

[Lean source](../PeriodBoundaryDual.lean) · [Supporting files](../PeriodBoundaryDual/)

`SharpPeriods.BoundaryDual.verified` proves `Claims` for the dual connection $-A^{\mathsf t}$. A full lattice pairs integrally with its dual under the ordinary row dot product.

* `Reflection` proves the Leibniz identity, reflection of the residual spectrum, and the two precise interval identities. The dual of $V^\alpha$ is $V^{\gt 1-\alpha}$ of the dual connection. The dual of $V^{\gt \alpha}$ is $V^{1-\alpha}$.
* `Residue` constructs the perfect pairing of the $\alpha$ and $1-\alpha$ grades. It is evaluation at zero of $t(x\cdot y)$, which is holomorphic on the indicated lattices. The normalized nilpotent operators are negative adjoints. The proof uses an arbitrary linear extension of evaluation for bilinear operations in the ambient meromorphic space. The theorem states the genuine germ evaluation formula, so the pairing is independent of that choice.
* `Annihilator` proves compatibility with arbitrary meromorphic subspaces. Their intersections with a lattice are saturated, so an integral covector there extends to one on the whole lattice. Consequently specialization of the annihilator gives precisely the annihilator of the specialized space.
* `Theorem` proves that the meromorphic dual Hodge and weight steps are bounded exhaustive flags, Griffiths transversality is preserved, and the two systems satisfy the same C1 freeness test.

This pairing uses the left V-index on the full localization. At the unipotent character the reflected grade can be zero. The normal coordinate gives the isomorphism between grades zero and one.

</details>

<a name="periodboundarydualweights"></a>

<details>
<summary>The two boundary tests under duality · <code>PeriodBoundaryDualWeights</code></summary>

[Lean source](../PeriodBoundaryDualWeights.lean) · [Supporting files](../PeriodBoundaryDualWeights/)

The closed target `SharpPeriods.BoundaryDualWeights.verified` proves `Claims`.

* `Monodromy` dualizes the relative monodromy filtration over any field through a perfect pairing. A nonzero scalar multiple of the transpose has the dual filtration with reversed weights, negated centers in reverse order, and the annihilator of $M_{-j-1}$ at index $j$. The proof exchanges the injectivity and surjectivity conditions on the double grades.
* `Theorem` applies this to the perfect residue pairing on the rational V-grades. Translation by the normal coordinate extends the positive-window relative monodromy criterion to all rational indices. Duality preserves each of C1 and C2 separately. For the duality of C2 the hypotheses on the original operator and weights specify their increasing bounded chain and horizontal invariance. These are proved for every accepted geometric realization.

On a smooth algebraic base the two tests hold on all meromorphic discs exactly when the dual meromorphic systems pass on algebraic arcs. This is a duality theorem for the filtered disc systems. It does not require presenting the dual local system as the cohomology of another family.

</details>

## Algebraic arcs and normal crossings

Both tests reduce to [unipotent algebraic arcs](#periodboundarytesting). The number of checks on each arc is finite, but the quantifier over arcs is unrestricted. A [compactification criterion](#periodboundaryoverlap) uses given logarithmic charts and extended steps of each filtration.

<a name="periodboundarydensity"></a>

<details>
<summary>Algebraic curve tests for freeness · <code>PeriodBoundaryDensity</code></summary>

[Lean source](../PeriodBoundaryDensity.lean) · [Supporting files](../PeriodBoundaryDensity/)

`SharpPeriods.BoundaryDensity.verified` proves a reduction from convergent meromorphic germs to algebraic arcs. Start with a finite type complex algebra `R`, a matrix connection satisfying `CurveTest.Test` and two families of submodules of a finite free module. Assume their spans at every meromorphic point are bounded exhaustive filtrations.

The following are equivalent.

* On every algebraic arc where a logarithmic lattice with nilpotent residue exists, the double grades of the two induced filtrations on that lattice are free.
* At every meromorphic point, the same freeness holds after passing to a power cover with nilpotent residue.

Any such power cover works. The latter condition is invariant under all nonconstant holomorphic changes of parameter fixing zero. The last clause also treats unramified lattices whose rational residue labels lie in a fixed set separated from its positive integral translates.

`BoundaryRegular.approximation` approximates the germ to arbitrarily high order while preserving all equations of its image. A pivot on a nonzero coordinate gives eventual equality of ranks, even for modules over a ring with zero divisors. Approximating lifts of generators of the special fiber then gives equality of the limiting subspaces in any fixed meromorphic frame. The normalized lattice and its residue also persist. Applying the dimension criterion separately to each intersection avoids a uniformity assumption on the approximating sequence across infinitely many filtration steps.

The test is a freeness criterion. It places no automatic admissibility condition on arbitrary mixed filtrations.

</details>

<a name="periodboundarytesting"></a>

<details>
<summary>Testing the two boundary conditions on algebraic arcs · <code>PeriodBoundaryTesting</code></summary>

[Lean source](../PeriodBoundaryTesting.lean) · [Supporting files](../PeriodBoundaryTesting/)

`SharpPeriods.BoundaryTesting.verified` applies to a regular realization of relative cohomology with specified graded-polarizable mixed flags. Both boundary conditions on every meromorphic disc are equivalent to both conditions on all unipotent algebraic arcs in affine bundle charts of any one regular realization with these flags.

Freeness follows from approximation preserving filtered ranks and central fibers. For rational monodromy a free homotopy on a sufficiently small disc preserves the test by transport of the stalk and its weight filtration. The arc used for this homotopy need not be one of the arcs used for the approximation. Polynomial expansion proves that ramification preserves algebraicity of an arc, so it suffices to use arcs with unipotent monodromy.

`FiniteOn` compares intersection dimensions for finitely many Hodge and weight indices and applies the rational linear monodromy test at one positive turn. In a weight grade of shift `a i` and depth `n i` the Hodge indices are bounded. `slots` uses the explicit symmetric interval of radius `1 + ∑ i, (|a i| + n i)`, including the zero and full steps. `deck` verifies the unipotence hypothesis from the analytic deck matrix. A normalized lattice exists for each unipotent algebraic arc.

The number of linear tests per arc is finite. The quantifier over algebraic arcs remains unrestricted.

</details>

<a name="periodboundarydense"></a>

<details>
<summary>Dense-open testing and finite jets · <code>PeriodBoundaryDense</code></summary>

[Lean source](../PeriodBoundaryDense.lean) · [Supporting files](../PeriodBoundaryDense/)

`SharpPeriods.BoundaryDense.verified : SharpPeriods.BoundaryDense.Claims` is the closed target. It concerns an accepted smooth mixed realization with the prescribed graded-polarizable flags of a geometric pair.

* In any integral affine bundle chart, the limiting Hodge and weight flags and the logarithmic residue in a fixed unipotent frame survive every sufficiently high-order meromorphic perturbation of the coordinates. `Agreement` keeps the ramification degree and meromorphic gauge unchanged. It includes equivalences of both admissibility tests for the two germs.
* `outside` realizes these same data on an algebraic arc avoiding any prescribed nonzero equation on the chart.
* `criterion` tests each of the two conditions on algebraic arcs in an arbitrary Zariski dense open of the base. Membership means eventual membership on the punctured disc, as shown by `located`.
* `dominant` applies the normal-crossings criterion of [`PeriodBoundaryOverlap`](#periodboundaryoverlap) to a quasi-compact dominant morphism locally of finite presentation from a new stratum. `over_dense` more generally takes a morphism locally of finite type whose image contains a dense open.

**Proof**

`Approximation` finds a nonzero polynomial in the differential coordinates divisible, after evaluation, by a prescribed nonzero function. The coordinate functions make the function field algebraic over the field they generate. A polynomial cannot vanish on a product of infinite sets in the meromorphic field. The implicit motion theorem therefore perturbs the coordinate functions by arbitrarily high powers of the parameter and moves the germ away from the closed subset.

`Stability` proves constant individual and joint ranks on each integral chart, using opposedness on the weight grades. These ranks persist on meromorphic field points. In a fixed unipotent frame, the limit of a subspace is unchanged by sufficiently close perturbations of the generators if the rank stays fixed. The transformed logarithmic matrix stays integral and has exactly the same reduction.

`Jets` uses the bounded filtration to obtain simultaneous agreement for all steps. An algebraic approximation after the initial displacement still avoids the closed subset. `Theorem` changes to integral charts, uses the scheme image test of [`PeriodBoundaryPuiseux`](#periodboundarypuiseux) and applies Chevalley's theorem for dominant morphisms.

The jet order depends on the germ, chosen coordinates and frame. The theorem gives no uniform numerical bound. For a compactification criterion one must still provide the logarithmic charts and their separate extended flag steps.

</details>

<a name="periodboundarycrossings"></a>

<details>
<summary>Simultaneous contact orders on a normal-crossings chart · <code>PeriodBoundaryCrossings</code></summary>

[Lean source](../PeriodBoundaryCrossings.lean) · [Supporting files](../PeriodBoundaryCrossings/)

`SharpPeriods.BoundaryCrossings.verified` proves `Claims`. The chart has a smooth integral coordinate algebra over the complex numbers. A subset of an étale coordinate system marks the divisor. The matrices describe the connection along the marked Euler fields and the remaining coordinate fields.

* `Pullback` proves from flatness that the residual matrices commute at every intersection. If individual residues there are nilpotent, so is their sum weighted by the contact orders. Pulling back along a convergent disc gives a holomorphic Euler matrix with exactly this value at zero.
* `Contacts` realizes all nonnegative integral contact vectors, with positive entries exactly at the marked coordinates vanishing at the center. A disc can moreover avoid any specified proper principal closed subset off zero. The proof uses the local analytic inverse, density of a principal open, and continuation along a monomial coordinate path.
* `Rank` constructs a single algebraic pivot witness for the rank of any submodule of a finite free module. A step of full generic rank at the center specializes across every disc to the specified fiber. Joint rank preservation on all discs of one fixed contact vector is equivalent to full generic rank of the sum of the two steps at the center.
* `Theorem` handles regular Hodge and weight steps for which the separate ranks are locally constant. A horizontal change of basis on the punctured curve identifies the specialized flags and the nilpotent residue, even on a ramified cover. For an accepted realization, C1 is the joint rank test and C2 is existence of the unique relative filtration for the weighted sum. The local criterion on all contacts consists of the rank test for each sum of steps and the relative filtration test for every integral contact vector.

The criterion does not assume a common relative filtration across different contact vectors or assert its existence. Nilpotence of the separate residual matrices and the separate regularity of the flag steps are inputs on this chart.

</details>

<a name="periodboundaryoverlap"></a>

<details>
<summary>The disc tests on a specified logarithmic compactification · <code>PeriodBoundaryOverlap</code></summary>

[Lean source](../PeriodBoundaryOverlap.lean) · [Supporting files](../PeriodBoundaryOverlap/)

`SharpPeriods.BoundaryOverlap.verified : SharpPeriods.BoundaryOverlap.Claims` is the closed target.
It concerns the two separate tests for the given smooth mixed realization and the conjunction `BoundaryMixed.Both`.
For a compactification with logarithmic frames as below, the tests are equivalent to the following conditions on the charts.

* At every complex point, each sum of a Hodge step and a weight step has the rank it has at the generic point.
* For each vector of contact orders at that point, the corresponding sum of residues has a unique relative monodromy filtration for the given weights.

The orders are positive integers on exactly the components through the point and zero otherwise.
The second condition quantifies over all such vectors.
The comparison uses the actual transported cohomology and the specified Hodge and weight flags.

**Presentation and hypotheses**

A `Patch` is an affine smooth integral open chart on a scheme `Y`.
A product of marked coordinates cuts out the complement of the open stratum in the chart.
The `BoundaryCrossings.Model` supplies a flat logarithmic matrix with nilpotent residues, and polynomial-module steps of the two flags with individually constant rank on complex points.
The data do **not** prescribe the ranks of the sums.
An `Overlap` gives algebraic coordinates, a change of frame, and the compatible maps of schemes on an open subset of the punctured chart.
`Algebraic` checks mutually inverse matrices, the connection equation along coordinate fields, and equality of spans for both flags.
These overlaps cover the punctured chart.

`compactification` takes an open immersion of the base into `Y`.
The chart family covers the closure of its image.
Universal closedness of `Y` over the complex numbers suffices, so a proper compactification is allowed.
No compactification or log presentation is constructed by this theorem.

`result` also allows a new stratum `Z` mapping to the base and to `Y`.
Its map to `Y` must be a monomorphism.
`Lifts` asks that each point of the base over the meromorphic germ field lift to `Z` after some power substitution.
The necessary conditions need neither this hypothesis nor compactness.

**Proof**

`Equations` evaluates the algebraic frame identities along arbitrary meromorphic field points.
`Lifts` compares points of different affine charts on a common neighborhood. Finite type implies simultaneous eventual equality of their meromorphic representatives. It applies the valuative criterion to the local ring of convergent germs, then factors the resulting map through the open chart of its center.
`Theorem` proves both directions, using invariance under ramification and the prescribed-contact arcs of [`PeriodBoundaryCrossings`](#periodboundarycrossings).
The conclusion is a criterion for [Saito's disc tests](https://arxiv.org/pdf/1307.2140), Remark 3.2. It makes no existence or automatic-admissibility claim for arbitrary mixed flags.

</details>

## Pullback and descent of a variation

Distinguish [transport of specified filtrations](#periodboundarymaps) from [construction by descent](#periodboundarytrace). On a proper surjective étale cover, the compared subspaces must agree over each base point. The graded polarizations downstairs are obtained by summing over the sheets.

<a name="periodboundarymaps"></a>

<details>
<summary>Smooth mixed inverse images and admissibility · <code>PeriodBoundaryMaps</code></summary>

[Lean source](../PeriodBoundaryMaps.lean) · [Supporting files](../PeriodBoundaryMaps/)

`SharpPeriods.BoundaryMaps.verified : SharpPeriods.BoundaryMaps.Claims` is the closed target.
Let `i` be an algebraic map of smooth bases, and let `C` identify the relative cycles over the source with the cycles of the target pair at its image, compatibly with continuation. This is the existing `GeometricComparison.Compatible` structure. Both realizations are regular geometric realizations.

* Given a rational comparison and an accepted mixed system on the target, `pull` constructs graded-polarizable algebraic module flags on the source. The two extracted Betti flags are the pullbacks of the specified ones. Admissibility of the target implies admissibility of this construction.
* For any two accepted systems with matching Betti flags, `disc` compares each condition on a meromorphic disc and its composite with the base map. A unique comparison of flat frames identifies the residues, the limiting Hodge and weight flags, and the relative monodromy filtration whenever it exists.
* `criterion` gives descent from any family of such comparisons whose base maps are locally of finite type and whose scheme images cover a dense open. All the source systems pass each test if and only if the target does. `descends` is the single-map version. `BoundaryDense.dense_cover` supplies the dense-open hypothesis for a quasi-compact dominant morphism locally of finite presentation.

**Proof**

`Frames` compares horizontal germs on the upper half-plane using uniqueness in the actual Betti systems. The unique flat identification conjugates their deck transformations. This gives exact agreement in a common Deligne interval after the same ramification. The limits agree by uniqueness of extension of the subspaces. The unipotent chart computes the relative monodromy condition.

`Base` realizes the comparison along scheme-valued meromorphic field points and lifts generic tests after a power substitution. `Theorem` uses the existing algebraic inverse image and rational graded comparison to build the source system.

The admissibility descent theorem concerns prescribed compatible flags. It does not deduce the existence of target flags from arbitrary source flags.

</details>

<a name="periodboundaryrestriction"></a>

<details>
<summary>Admissibility from compatible Betti systems · <code>PeriodBoundaryRestriction</code></summary>

[Lean source](../PeriodBoundaryRestriction.lean) · [Supporting files](../PeriodBoundaryRestriction/)

`SharpPeriods.BoundaryRestriction.verified : SharpPeriods.BoundaryRestriction.Claims` treats accepted mixed systems with different weight lists and choices of regular realization. The two filtrations must correspond at every integer on the compared fibers. The flat comparison must respect the rational structures. Admissibility pulls back for any scheme map and is equivalent when the map is locally of finite type and its image contains a dense open.

`Links` can construct the comparison without a stable system on a common ambient base. `Link` identifies the actual cycles, path transport in both directions and the integral cohomology lattice with those of another family over complex points of that base. `chart` gives the link for a stable pullback of an ordinary pair. Compatible maps to the ambient base give an integral comparison between the two stable systems.

`Theorem` also allows a collection of sources covering a dense open. `Link.covers` verifies compatibility using common fields of weight and Hodge subspaces on the original fibers. The proof transfers the mixed system to the source using [`PeriodBoundaryMaps`](#periodboundarymaps), applies [`PeriodBoundaryIndex`](#periodboundaryindex) and invokes the dense-open disc criterion.

</details>

<a name="periodboundarypuiseux"></a>

<details>
<summary>Ramified meromorphic points and surjective scheme covers · <code>PeriodBoundaryPuiseux</code></summary>

[Lean source](../PeriodBoundaryPuiseux.lean) · [Supporting files](../PeriodBoundaryPuiseux/)

`SharpPeriods.BoundaryPuiseux.verified : SharpPeriods.BoundaryPuiseux.Claims` is the closed target.

* Every monic polynomial with meromorphic coefficient germs at the origin splits completely after a power substitution. Analytic coefficients give analytic roots. The ramification index `Alteration.Clusters.common r` depends only on the degree `r` and equals the product of the first `r` factorials.
* A finite field extension of the field `CurveTest.DiscGerm.K` embeds back in that field with the same substitution of degree determined by the extension dimension.
* For any scheme morphism locally of finite type, a meromorphic field point lifts after ramification precisely when its scheme point is in the image.
* For any surjective morphism locally of finite type, `criterion` applies the full `BoundaryOverlap` criterion to a specified logarithmic presentation over the source. It proves the required lifting property. The morphism need not be finite or étale.

**Proof**

`Roots` translates a polynomial by the mean of its roots. The minimum ratio of a nonzero coefficient order to its distance from the leading degree determines a power substitution and a scaling. The normalized polynomial at zero has at least two distinct roots. The implicit coprime factorization theorem splits its analytic germ into two lower-degree factors. Induction and a common multiple combine the two root lists. A power of the parameter clears the poles of a meromorphic family.

`Theorem` lifts the eventual factorization to a polynomial identity in the germ field. It embeds a finite extension by the primitive element theorem, takes a finite extension point in an affine patch of the fiber by Zariski's lemma, and composes the resulting lift with the projection. A pointwise condition on the scheme image is sufficient because the pullback along the field point is nonempty.

The compactification, logarithmic charts and individual step extensions in `BoundaryOverlap.Patch` remain hypotheses of the last result. These arguments do not construct a resolution of singularities or a mixed Hodge module. The ramification bound for a single polynomial does not bound the degrees of the points chosen on arbitrary fibers.

</details>

<a name="periodboundarydescent"></a>

<details>
<summary>Smooth descent of filtrations · <code>PeriodBoundaryDescent</code></summary>

[Lean source](../PeriodBoundaryDescent.lean) · [Supporting files](../PeriodBoundaryDescent/)

The closed certificate is `SharpPeriods.BoundaryDescent.verified : SharpPeriods.BoundaryDescent.Claims`.

Let $f:X\to Y$ be a smooth surjection of smooth complex bases. A compatible identification of the relative cycles identifies the complex period bundles over $X$. A step on $X$ is `Constant` if the subspace it defines at a point of $Y$ is independent of the lift. An algebraic step descends uniquely if and only if this holds. No rationality of that step is needed.

* `Functions` proves descent of regular functions constant on complex fibers. Smoothness makes the affine fiber product reduced. Specialization gives equality on that tensor product. The faithfully flat equalizer then represents the common value uniquely over the base. Open images and principal restrictions give the local version.
* `Generators` uses the same nonvanishing minor to normalize all the generators. The normalized minors agree on the fibers because the underlying subspaces agree. They descend to regular functions and give a local direct summand of the downstairs bundle.
* `Steps` verifies that these generators represent the actual Betti subspaces by applying the horizontal algebraic comparison to a basis of sections.
* `Transverse` lifts arbitrary vector fields by formal smoothness over the dual numbers. The horizontal comparison then proves Griffiths transversality downstairs.
* `Flags` treats rationality, flatness and compatibility of the resulting steps. `Theorem` gives the closed criterion for an entire bifiltration. Once a graded polarization of the descended data is specified, it also gives equivalences for C1 and C2 and for their conjunction.

This group works for positive-dimensional smooth fibers. It descends the flags and does not assume in the construction of the steps that a polarization has already descended. Fiberwise independence refers to the actual comparison on relative cohomology. Arbitrary flags on the same unfiltered local system need not satisfy it.

</details>

<a name="periodboundaryfinite"></a>

<details>
<summary>The generic locus of a finite covering · <code>PeriodBoundaryFinite</code></summary>

[Lean source](../PeriodBoundaryFinite.lean) · [Supporting files](../PeriodBoundaryFinite/)

[Theorem.lean](../PeriodBoundaryFinite/Theorem.lean) gives `SharpPeriods.BoundaryFinite.verified : Claims`. For a dominant algebraic map between integral affine schemes of finite type over ℂ, suppose the extension of coordinate rings is algebraic. Equivalently for the application, one can supply an inclusion of the source ring into a field algebraic over the target fraction field, compatible with the ring map. The theorem produces a nonzero element of the target ring. Above its principal open, and after every further nonempty principal restriction, both bases are smooth and the map is finite, étale and surjective.

On each such open the [trace descent theorem](#periodboundarytrace) holds simultaneously for all pairs, all rational comparisons along the restricted map and all accepted systems upstairs. The choice of open is independent of those data. The conclusion concerns the generic locus. No extension across the omitted closed subset is asserted.

[Open.lean](../PeriodBoundaryFinite/Open.lean) uses characteristic-zero separability at the generic point, the étale locus and simultaneous integral multiples of finitely many algebra generators. The proof of surjectivity uses lying over.

</details>

<a name="periodboundarycover"></a>

<details>
<summary>Proper étale maps on complex points · <code>PeriodBoundaryCover</code></summary>

[Lean source](../PeriodBoundaryCover.lean) · [Supporting files](../PeriodBoundaryCover/)

[Theorem.lean](../PeriodBoundaryCover/Theorem.lean) gives `SharpPeriods.BoundaryCover.verified : Claims`. An étale scheme map over a smooth complex scheme induces a local homeomorphism on complex points. If the scheme map is proper, its map on complex points is a covering with finite fibers. Empty fibers are allowed. There is no global separation or quasi-compactness hypothesis on the base.

[Points.lean](../PeriodBoundaryCover/Points.lean) proves local invertibility in affine differential coordinates. [Trace.lean](../PeriodBoundaryCover/Trace.lean) treats compact separated sources, then proves local constancy of a trace in an arbitrary additive commutative monoid. Local constancy at each point of the specified fiber suffices. [Theorem.lean](../PeriodBoundaryCover/Theorem.lean) uses base change over affine opens to remove the global assumptions on the source. This supplies the topological part of the trace construction for graded polarizations.

</details>

<a name="periodboundarytrace"></a>

<details>
<summary>Descent of geometric mixed variations by trace · <code>PeriodBoundaryTrace</code></summary>

[Lean source](../PeriodBoundaryTrace.lean) · [Supporting files](../PeriodBoundaryTrace/)

[Theorem.lean](../PeriodBoundaryTrace/Theorem.lean) gives `SharpPeriods.BoundaryTrace.verified : Claims`. Let a proper surjective étale map of smooth complex bases carry a rational comparison of the transported cohomology of two geometric pairs. A graded-polarizable rational system accepted upstairs descends if and only if its Hodge and weight **subspaces** agree on each fiber after comparison. Both disc tests are equivalent upstairs and downstairs. The conclusion holds in any of the specified regular perverse realizations. In particular it applies to finite étale covers. The rank or number of sheets need not be constant across the base.

[Sum.lean](../PeriodBoundaryTrace/Sum.lean) recovers each pure Hodge summand from conjugation and the Hodge filtration. It proves positivity of a sum of polarizations with the same summands. [Source.lean](../PeriodBoundaryTrace/Source.lean) identifies each weight quotient across the chosen comparison. [Polarization.lean](../PeriodBoundaryTrace/Polarization.lean) proves that rationality and agreement of the subspaces force agreement of the conjugations and summands. The sum of the lifted forms is rational and flat by the local trace theorem of [BoundaryCover](#periodboundarycover).

The Hodge and weight flags are unique downstairs. The polarizations are explicitly the **sums** over the fibers. Their individual values need not descend, and uniqueness of the polarizations is not asserted. If the comparison preserves integral structures, any common multiplier making all forms on one fiber integral works for the descended form too. The theorem assumes an accepted variation upstairs. It reproduces the algebraic subbundles and transversality downstairs by [smooth descent](#periodboundarydescent).

</details>

<a name="periodboundaryexcision"></a>

<details>
<summary>Proper modifications of a family of pairs · <code>PeriodBoundaryExcision</code></summary>

[Lean source](../PeriodBoundaryExcision.lean) · [Supporting files](../PeriodBoundaryExcision/)

`SharpPeriods.BoundaryExcision.verified : Claims` transfers a specified
graded-polarizable system through a proper modification of separated
pairs over the same smooth base. The pairs must be homologically
stable. The marking pulls back exactly and every point of its
complement has a unique preimage. No hypothesis is placed on the
fibers above the marking. The total modification is a continuous
proper map on complex points, for instance the map `Change.ofScheme`
induced by a universally closed scheme morphism.

* `Comparison` proves the integral excision statement for every
  cohomological degree. Algebraic markings have neighborhood
  deformations on the actual fibers. The comparison uses the
  pushforward on singular cycles and the inverse dual on cohomology.
  These maps preserve parallel transport and the full integral
  image, so they identify the rational structures.
* `Theorem` supplies the maps and excision hypotheses from the
  total family. In the chosen common cohomological degree, it
  transports **both** specified filtrations and preserves
  admissibility in both directions on every regular realization.

The internal transfer argument uses
[BoundaryTrace](#periodboundarytrace) for the identity
of the base. It also applies to other specified integral Betti
identifications preserving transport. The theorem transports a
given mixed structure and makes no uniqueness assertion for
unrelated filtrations.

</details>

## Quotients and Hodge–Tate systems

For an accepted [Hodge–Tate system](#periodboundarydiagonal), C2 is automatic. To prove C1 for a quotient, check the hypotheses on the [projected subspaces](#periodboundaryprojection). For the [joint quotient in weights zero and two](#periodboundarysum), relations must lie in the lowest weight.

<a name="periodboundarydiagonal"></a>

<details>
<summary>Hodge–Tate specialization and empty weight grades · <code>PeriodBoundaryDiagonal</code></summary>

[Lean source](../PeriodBoundaryDiagonal.lean) · [Supporting files](../PeriodBoundaryDiagonal/)

`SharpPeriods.BoundaryDiagonal.verified : SharpPeriods.BoundaryDiagonal.Claims` applies to an accepted smooth system for a geometric pair. The test uses its actual Hodge and weight filtrations indexed by all integers. Odd weight grades must vanish, and the Hodge filtration on each grade of weight $n$ must vanish above $n/2$. Purity gives the other half of the Hodge–Tate condition. The chosen indexing of the finite filtration may include empty odd grades.

* `Monodromy` proves that each loop satisfying `RelativeBetti.Monodromy.Conclusion` has a relative monodromy filtration. Over both the rationals and the complex numbers this filtration equals the original weight filtration. Graded polarizations give unitary actions on the nonzero grades. The unipotent power therefore acts trivially there. Empty odd grades ensure the resulting logarithm lowers weights by two.
* `Theorem` treats meromorphic discs in arbitrary unipotent logarithmic charts. Passing both disc tests is equivalent to existence of the unique limiting mixed Hodge structure and to the one-step Hodge filtration on each limiting weight grade. The limit uses the actual Betti lattice, has the original weights and satisfies `DeligneTate.graded`.

In this class C2 is automatic. C1 still requires the specialized intersections of Hodge and weight steps to have the expected dimensions.

</details>

<a name="periodboundaryprojection"></a>

<details>
<summary>Horizontal maps and projection of boundary flags · <code>PeriodBoundaryProjection</code></summary>

[Lean source](../PeriodBoundaryProjection.lean) · [Supporting files](../PeriodBoundaryProjection/)

The closed certificate is `SharpPeriods.BoundaryProjection.verified : SharpPeriods.BoundaryProjection.Claims`. The two pairs are stable over the same smooth base. The input `Map P Q` is a fiberwise cycle map from Q to P preserving the given topological transport. Its transpose `field` maps the cohomology of P to that of Q. Different ranks and noninvertible maps are allowed.

* `Algebra` obtains the unique algebraic horizontal map on any regular perverse realizations. Locally constant image rank suffices to project a subbundle. An integral surjection carries rational parallel weights and finite monodromy of the weight grades to the quotient.
* `Frames` identifies the constant linear map in any two flat frames over the same punctured disc. Spectral interpolation on the direct sum produces one polynomial for both normalized logarithms when the common residue set contains no two different elements differing by an integer.
* `Limits` intertwines the residues and exponential untwisting at every positive ramification and every such choice of residues. The image of the limit lies in the limit of the image. Equality holds precisely when the dimension of the intersection with the kernel does not jump. It always holds for a parallel flag step.
* `Descent` proves a sufficient condition for the freeness test C1 on the image flags. At every point for every Hodge and weight step, one of the two projections must vanish or their source sum must contain the kernel. The rank criterion then gives freeness of the actual double graded quotients on the Deligne extension.

General projected flags can acquire new limiting intersections. The C1 result states its kernel hypothesis explicitly. It makes no assertion that C2 descends for arbitrary quotients.

</details>

<a name="periodboundaryspan"></a>

<details>
<summary>Freeness from several Betti maps · <code>PeriodBoundarySpan</code></summary>

[Lean source](../PeriodBoundarySpan.lean) · [Supporting files](../PeriodBoundarySpan/)

The closed certificate is `SharpPeriods.BoundarySpan.verified : SharpPeriods.BoundarySpan.Claims`. The input includes accepted variations on actual pairs over the same smooth base, and finitely many transport-preserving cycle maps giving jointly surjective maps on cohomology. Ranks and degrees may differ.

For each pair of target Hodge and weight steps, `Spans` asks either that they be nested throughout the base, or that in each source a Hodge and a weight step spanning the whole fiber map into the two target steps. Then the freeness condition C1 on a meromorphic disc follows from the corresponding conditions in the sources.

`Fibers` chooses a common puncture for the algebraic systems and specializes their maps in normalized unipotent charts. `Spanning` puts all charts on one ramified cover. For non-nested steps the limiting sum contains the range of every specialized map, hence is the whole fiber. For nested steps the limiting inclusion suffices. The rank test proves freeness of the double graded quotients. This argument establishes a sufficient condition and does not require the maps to be invertible or the source weights to be the same.

</details>

<a name="periodboundarytate"></a>

<details>
<summary>Projection of mixed Tate variations · <code>PeriodBoundaryTate</code></summary>

[Lean source](../PeriodBoundaryTate.lean) · [Supporting files](../PeriodBoundaryTate/)

The closed certificate is `SharpPeriods.BoundaryTate.verified : SharpPeriods.BoundaryTate.Claims`.

* `Variation` first proves an independent result for arbitrary Hodge steps. Projection by a horizontal cycle map preserves algebraic Griffiths transversality if the projected steps have locally constant rank. In a flat target frame, one lifts generators at a single point to algebraic source sections. Their projected values span nearby, so the Leibniz rule proves transversality on every holomorphic probe.
* `Quotient` deals with an integral surjection and a finite increasing chain of rational parallel weights. The source has a mixed Tate system with finite monodromy on its grades. The kernel must lie in the first weight step after zero. The Hodge steps on the quotient then have locally constant rank automatically. The construction supplies integral parallel positive forms on the weight grades, algebraic Hodge and weight subbundles and both disc conditions. It uses C1 of the source. C2 follows from the Tate grading.
* `Comparison` proves that all Hodge and weight steps of the unipotent limiting fiber are the precise images of the source steps. On each side the relative monodromy filtration is uniquely the integer-indexed weight filtration. These statements hold in every pair of frames on the same disc at every common unipotent ramification.
* `Theorem` specializes to the genuine marked affine-line family. An integral quotient with kernel in the absolute-loop annihilator needs no additional filtration, polarization or disc assumptions. The result compares all regular perverse realizations of the two pairs.

The image of the filtration is prescribed. The parallel forms on the grades are constructed from finite monodromy. There is no uniqueness claim for those polarization forms.

</details>

<a name="periodboundarysum"></a>

<details>
<summary>Joint quotients of mixed Tate systems · <code>PeriodBoundarySum</code></summary>

[Lean source](../PeriodBoundarySum.lean) · [Supporting files](../PeriodBoundarySum/)

The closed certificate is `SharpPeriods.BoundarySum.verified : SharpPeriods.BoundarySum.Claims`. Consider finitely many relative cohomology systems on actual pairs over the same smooth base, with weights zero and two. Supply maps to the target cohomology that respect transport and the integral lattice. Their ranges together must generate the target. Every relation among the images must be supported on the lowest weight spaces of the sources.

* `Weights` shows that sums of images carry rational parallel weights with finite monodromy on the grades. It also proves algebraic generation of sums of Hodge steps.
* `Two` proves complementarity in the target. The lowest weight and total ranks are locally constant, so the complementary Hodge bundles have locally constant rank. Transversality follows from the two consecutive Hodge indices.
* `Theorem` constructs the integral graded polarizations and proves both admissibility tests. The freeness proof uses `BoundarySpan`. In the case of moving marked punctured lines the input involves only the lines, the geometric systems and the integral projection maps. It gives the precise fiber formulas for both filtrations.

For general source systems the input includes accepted filtrations, finite monodromy on the grades and the first test on all meromorphic discs. The second test follows from the Tate structure.

</details>

## Pinching moving punctured lines

A [labeled normalization](#periodboundarycurves) describes a singular curve by specifying which marked points of a moving punctured line coincide in its image. The [root-of-unity criterion](#periodboundarysplitting) detects rational splitting on a single fiber. Follow [descent for several components](#periodboundaryunion) to remove the labels.

<a name="periodboundarypinching"></a>

<details>
<summary>Moving pinched curves · <code>PeriodBoundaryPinching</code></summary>

[Lean source](../PeriodBoundaryPinching.lean) · [Supporting files](../PeriodBoundaryPinching/)

The closed certificate `SharpPeriods.BoundaryPinching.verified : SharpPeriods.BoundaryPinching.Claims` concerns relative singular homology of actual pairs. Its input consists of a moving punctured line, finitely many distinct continuously varying marks, and a proper map on total spaces that is onto on each fiber. Different points can be identified only in the marked set. The collision pattern and the choice of surviving relative marks must be locally constant in the base. No prior triviality or cohomology comparison is required.

* `Maps` and `Products` restrict properness and descend a jointly continuous product chart through a quotient map. Joint continuity is proved in both directions.
* `Moving` constructs products both for the stated pair and for the enlarged relative locus containing the images of all marks. This proves stability for both.
* `Excision` descends a neighborhood deformation of the marks. Discreteness makes each marked track stationary, so the deformation respects point identifications. Integral relative excision gives an isomorphism for normalization of the enlarged pair in every degree.
* `Theorem` reverses that isomorphism, composes it with inclusion of the smaller marking and compares actual homology on pullbacks along arbitrary continuous paths. The transpose on cohomology carries integral classes to integral classes. In degree one it is onto, and its kernel annihilates every absolute loop on the normalization.

The argument allows the final relative locus to be empty. The auxiliary line marking has at least one member. This group is topological. Its kernel statement identifies the geometric weight-zero subspace needed for the mixed Tate quotient theorem.

</details>

<a name="periodboundarycurves"></a>

<details>
<summary>Mixed Tate admissibility for moving singular rational curves · <code>PeriodBoundaryCurves</code></summary>

[Lean source](../PeriodBoundaryCurves.lean) · [Supporting files](../PeriodBoundaryCurves/)

The closed certificate is `SharpPeriods.BoundaryCurves.verified : SharpPeriods.BoundaryCurves.Claims`.

`Presentation M p i` gives a morphism from a moving punctured affine line over the same smooth affine base to the total space of the pair. It is universally closed and onto on complex points. The presentation specifies which marked sections can be identified and which remain in the relative locus. The equivalent geometric conclusions also hold with the more general topological input `Cover`, allowing locally constant patterns. The pair's degree-one stability follows from this input.

The variation has horizontal, rational weights zero and two, algebraic Hodge steps and parallel positive integral forms on the grades. It satisfies both meromorphic-disc conditions in every regular perverse realization. The comparison with normalization through the enlarged marking is explicit on ordinary fibers, on limiting Hodge and weight steps and on the relative monodromy filtrations. No flag or admissibility input is required.

`Fibers` obtains a homeomorphism to a reduced affine pinching for each fiber. `Theorem` identifies the filtration with `DeligneRationalCurves.intrinsic` for that model and for every compatible presentation of the same normalization by an affine model. Compatibility means the homeomorphism commutes with the normalization map, and the auxiliary marking covers the conductor. The intrinsic comparison does not claim that arbitrary homeomorphisms of curves preserve their mixed structures.

The normalization is a labeled punctured line with at least one auxiliary mark. The relative locus on the singular curve may be empty.

</details>

<a name="periodboundaryfamily"></a>

<details>
<summary>Families of pinched affine curves · <code>PeriodBoundaryFamily</code></summary>

[Lean source](../PeriodBoundaryFamily.lean) · [Supporting files](../PeriodBoundaryFamily/)

The closed certificate is `SharpPeriods.BoundaryFamily.verified : SharpPeriods.BoundaryFamily.Claims`.

Start with an affine smooth complex base, a line with finitely many labeled pole sections removed and at least one labeled auxiliary section. All these sections are pairwise disjoint, expressed by invertibility of their differences on the base. An arbitrary function on the auxiliary labels specifies which sections to identify. Any subset of the resulting labels may be retained as relative marks, including the empty subset.

* `Algebra` constructs the equalizer ring of functions whose values agree within each group and the ideal of the retained sections. Interpolation proves finiteness of the map from the punctured line. Lying over and the complex Nullstellensatz give surjectivity on complex points.
* `Presentation` uses interpolation and the product of the equations of the auxiliary sections to identify the fibers of the finite map and the relative locus. This yields a stable pair and a mixed Tate system directly from the specified algebraic data.
* `Specialization` constructs a linear retraction over the base and identifies the kernel and range of specialization at a complex point.
* `Geometry` and `Marked` prove the scheme pullback squares for the pinched curve and the closed relative subscheme. The induced homeomorphism of complex points commutes with normalization and takes the relative set to the cut by the specialized ideal.
* `Theorem` proves flatness over the base. A complex fiber is formally smooth precisely when the identification function is injective. On each such fiber, smooth or singular, `Result.intrinsic` identifies the filtrations of the family with the intrinsic rational-curve filtrations of `DeligneRationalCurves` using the actual scheme fiber.

For relative degree one, `Result.periods` supplies the horizontal comparison, graded polarizations, algebraic transversality, C1 and C2 for every regular perverse realization. It also compares the limits with those of the marked normalization. The input contains no filtration, trivialization, transport or boundary assumption. The result concerns these families and their degree-one geometric systems. It does not identify arbitrary singular varieties or construct an ambient category of mixed Hodge modules.

</details>

<a name="periodboundarysplitting"></a>

<details>
<summary>Splitting and monodromy on families of singular rational curves · <code>PeriodBoundarySplitting</code></summary>

[Lean source](../PeriodBoundarySplitting.lean) · [Supporting files](../PeriodBoundarySplitting/)

The closed certificate is `SharpPeriods.BoundarySplitting.verified : SharpPeriods.BoundarySplitting.Claims`.

In degree one the two Tate weights have a rational splitting respecting the Hodge filtration if and only if every ratio

$$\frac{b_j-a_k}{b_i-a_k}$$

is a root of unity for the pairs of sections which have the same image or whose images are both relative marks. Here $a_k$ ranges over the finite poles and $b_i,b_j$ over the labeled sections. The test uses exactly the Betti lattice and Hodge filtration constructed by `BoundaryCurves`.

* `Integral` projects integral singular paths along the normalization. The paths between the indicated sections give relative cycles, as do the circles about the poles. If the first Hodge step is rational, the circle periods force every normalized logarithmic class to agree with its rational projection on these cycles. Exponentiation gives the necessary torsion conditions.
* `Corrections` uses functions on the enlarged marking to change the endpoint periods without changing the projected class. The torsion conditions allow these corrections to make all periods on an integral basis of the marked normalization rational. Clearing denominators and projecting proves sufficiency.
* `Labels` identifies the projected spaces with the zeroth weight step and the first Hodge step. They are complementary, so a rational Hodge splitting is equivalent to rationality of the first Hodge step.
* `Example` identifies $1$ with $t$ in the punctured affine line $\mathbb C^*$, over $`\mathbb C\setminus\{0,1\}`$, with no relative marks. Every fiber is singular. Splitting is equivalent to $t$ being a root of unity. It holds at $-1$ and fails at $2$.
* `Theorem` proves that the parameter disc about $0$ is an actual meromorphic disc. Its Betti monodromy on absolute cohomology has infinite order. In the convention of inverse dual transport it takes $v$ to $v-w$ and fixes $w$. The latter class evaluates to $2\pi i$ on an integral cycle. C1 and C2 hold on this disc and, by `BoundaryFamily`, on all meromorphic discs for every regular perverse realization.

These are pointwise splitting tests. No assertion is made that fiberwise splittings assemble into a horizontal splitting of the family.

</details>

<a name="periodboundarydisjoint"></a>

<details>
<summary>Relative cohomology of disjoint marked components · <code>PeriodBoundaryDisjoint</code></summary>

[Lean source](../PeriodBoundaryDisjoint.lean) · [Supporting files](../PeriodBoundaryDisjoint/)

The closed certificate is `SharpPeriods.BoundaryDisjoint.verified : SharpPeriods.BoundaryDisjoint.Claims`. `Pieces` describes a finite disjoint decomposition with a continuous discrete label. The retraction for each component sends the other components into its marked part. A choice of one marked point in each part suffices for that requirement.

`Chains` checks the decomposition of the identity on the generators of the ordinary relative singular chain complex. Each singular simplex has a single component label. The proof works over every commutative coefficient ring and gives the corresponding identity in all homological degrees.

`Theorem` constructs the linear isomorphism from relative complex cohomology to the product over the components by actual restriction, with inverse the sum of pullbacks by the retractions. It detects the integral Betti lattice precisely. Two further lemmas assemble neighborhood deformations and properness from finitely many component maps.

</details>

<a name="periodboundarycomponents"></a>

<details>
<summary>Moving curves with several rational components · <code>PeriodBoundaryComponents</code></summary>

[Lean source](../PeriodBoundaryComponents.lean) · [Supporting files](../PeriodBoundaryComponents/)

`SharpPeriods.BoundaryComponents.verified : SharpPeriods.BoundaryComponents.Claims` covers families obtained from finitely many disjoint moving punctured lines. On each line there are finitely many distinct moving auxiliary sections, at least one. A proper map of total spaces is onto in each fiber. Identifications may occur between points of one component or of different components. The collision pattern and the choice of surviving relative marks are locally constant. An empty final marking is allowed.

* `Source` constructs continuous component inclusions and retractions respecting the auxiliary marks.
* `Products` moves all the marks and poles simultaneously and descends the product through the quotient. It proves local products and stability for the singular family.
* `Excision` enlarges the marking to include the images of all auxiliary points. Normalization induces an isomorphism on integral relative homology of the enlarged pair in every degree. Products and the isomorphism yield maps of the actual path transports.
* `Theorem` computes the surjective sum of the component maps on degree-one cohomology. Every relation restricts to zero on all absolute loops of each component. For moving algebraic lines over a smooth affine base, [BoundarySum](#periodboundarysum) constructs rational graded-polarizable mixed flags and proves both disc conditions in every regular perverse realization.

The positive construction uses the moving normalizations and their maps. No trivialization, filtration or monodromy data are assumed. Compatibility with changes of the component labels requires a separate comparison.

</details>

<a name="periodboundaryrational"></a>

<details>
<summary>Forgetting the labels of a singular rational curve · <code>PeriodBoundaryRational</code></summary>

[Lean source](../PeriodBoundaryRational.lean) · [Supporting files](../PeriodBoundaryRational/)

[Theorem.lean](../PeriodBoundaryRational/Theorem.lean) gives `SharpPeriods.BoundaryRational.verified : Claims`. Consider a pair of complex schemes over a smooth base. Suppose its pullback to a proper surjective étale affine cover admits a [labeled moving normalization](#periodboundarycurves). Each fiber of the starting pair has one affine coordinate ring and topological identification, and the fibers of the normalization diagram give finite birational algebraic presentations in those coordinates. These are the geometric inputs `Site` and `Covered`. The original relative marking may be empty.

The family of pairs downstairs has local topological products. Its relative degree-one cohomology has algebraic, graded-polarizable rational mixed filtrations passing both disc tests, in every regular perverse realization. In each fiber the flags are the intrinsic ones for **every** rational normalization chart of the indicated affine curve. This supplies the sheet invariance required by [trace descent](#periodboundarytrace). No Hodge or weight flags occur in the input.

[Sites.lean](../PeriodBoundaryRational/Sites.lean) and [Comparison.lean](../PeriodBoundaryRational/Comparison.lean) compare the actual relative cohomology maps, including the enlarged marking, with the common affine coordinates. [Pair.lean](../PeriodBoundaryRational/Pair.lean) descends local products and proves invariance. [Theorem.lean](../PeriodBoundaryRational/Theorem.lean) constructs the variation and proves the fiber formulas. This group assumes the existence of the cover and its algebraic fiber models.

</details>

<a name="periodboundaryunion"></a>

<details>
<summary>Descent of relative periods of reducible rational curves · <code>PeriodBoundaryUnion</code></summary>

[Lean source](../PeriodBoundaryUnion.lean) · [Supporting files](../PeriodBoundaryUnion/)

`SharpPeriods.BoundaryUnion.verified : Claims` applies to relative cohomology
in degree one. It uses a proper surjective étale cover of the smooth base.
On the cover the pair is a labeled pinching of moving punctured lines as
in [BoundaryComponents](#periodboundarycomponents). The
additional input `Covered` identifies the original fibers with affine
point spaces. Each component's polynomial map is finite and birational
onto its image. Their joint kernel consists of nilpotents.

* `Sites` proves that **every** algebraic punctured-line probe of a fiber
  factors through some component. The noninjective probe case uses the
  constant image, and the injective case uses integrality. The enlarged
  pairs agree under the actual pullback homeomorphisms.
* `Agreement` computes both subspaces of
  [BoundaryCanonical](#periodboundarycanonical) using the
  moving components. The integer-indexed filtrations agree after
  transfer through relative singular cohomology.
* `Theorem` descends local products and proves sheet independence of
  the filtrations from their intrinsic formulas.
  [BoundaryTrace](#periodboundarytrace) supplies a
  graded-polarizable variation and both meromorphic-disc conditions
  for every regular realization downstairs.

The existence and spreading of the algebraic normalization are separate
from this descent statement.

</details>

## Intrinsic Hodge and weight filtrations on curves

Start with [logarithmic periods of units](#periodboundarylogarithms). Pullbacks to marked punctured lines test the [intrinsic degree-one filtrations](#periodboundaryrelative). The [comparison on the scheme fiber](#periodboundaryfiberhodge) explains why the Deligne filtrations agree even when the fiber is nonreduced.

<a name="periodboundarylogarithms"></a>

<details>
<summary>Algebraic units on a smooth open curve · <code>PeriodBoundaryLogarithms</code></summary>

[Lean source](../PeriodBoundaryLogarithms.lean) · [Supporting files](../PeriodBoundaryLogarithms/)

For any regular unit on an affine algebraic curve and any smooth projective compactification, `period` integrates its logarithmic derivative on the ordinary Betti group relative to an arbitrary finite subset. The path integral is the increment of a continuous lift through the complex exponential. `realizes` proves equality on every representing relative singular chain.

`Derivative` proves the derivative and local primitive formulas. `Theorem` obtains quotients of analytic germs in the compactification directly from rational transition functions between affine charts. A nonvanishing value on a small disc ensures both germs are nonzero by the identity theorem. This gives at most simple poles and integer residues, without a hypothesis about limiting behavior of the unit. The actual relative period belongs to the first Hodge step of the compactification via `hodge`.

`SharpPeriods.BoundaryLogarithms.verified : SharpPeriods.BoundaryLogarithms.Claims` combines the chain, logarithmic, residue and Hodge conclusions.

</details>

<a name="periodboundarycanonical"></a>

<details>
<summary>Intrinsic filtrations on reducible affine curves · <code>PeriodBoundaryCanonical</code></summary>

[Lean source](../PeriodBoundaryCanonical.lean) · [Supporting files](../PeriodBoundaryCanonical/)

The closed certificate is `SharpPeriods.BoundaryCanonical.verified : SharpPeriods.BoundaryCanonical.Claims`. The construction takes place on degree-one relative singular cohomology with its integral Betti lattice. The definition of the two candidate steps uses only the complex affine coordinate ring and the relative marking.

* `Probes` tests pullbacks by every algebraic map from a marked punctured line. It uses the absolute-loop annihilator for weight zero and the span of logarithmic classes for the first Hodge step. For every finite enlargement of the marking, a class must admit a lift satisfying the corresponding tests. The resulting subspaces are functorial for regular maps respecting the marking.
* `Normalization` proves a calculation rule. Suppose finitely many normalized components cover the curve properly, their full auxiliary marking contains all multiple fibers, and every probe factors through a component. Integral relative excision on the enlarged pair identifies its cohomology with the product on the components. The weight and Hodge steps span it. On forgetting auxiliary marks the kernel lies in weight zero. Enlarging the marking preserves the calculation, which identifies the projected steps with the intrinsic ones.
* `Theorem` expresses each intrinsic step as the sum of the projections of the component steps. They are complementary. Weight zero is rational, and the resulting mixed Hodge structure is graded-polarizable and mixed Tate. Algebraic maps of such pairs preserve both filtrations.

`Cover` includes the factorization, properness and finite normalization presentation. The statement about a general ring is the intrinsic definition and its functoriality. The mixed structure requires the geometric presentation or the corresponding `Ready` properties. No claim of identification with arbitrary singular mixed Hodge modules is made.

</details>

<a name="periodboundaryrelative"></a>

<details>
<summary>Intrinsic filtrations with arbitrary affine markings · <code>PeriodBoundaryRelative</code></summary>

[Lean source](../PeriodBoundaryRelative.lean) · [Supporting files](../PeriodBoundaryRelative/)

`SharpPeriods.BoundaryRelative.verified : Claims` proves functoriality
of the relative degree-one mixed Tate structures under all
regular maps of pairs. It also proves existence and preservation
of both filtrations through a closed embedding covering the
unmarked locus, provided the source has the intrinsic structure.

* `Probes` extends
  [BoundaryCanonical](#periodboundarycanonical)
  by allowing infinite relative subsets. Each auxiliary enlargement
  adds only finitely many points. This agrees with the original
  definition for finite markings. The two subspaces are functorial
  even before testing that they are complementary.
* `Theorem` treats a closed embedding through its surjection on
  affine algebras. Every line probe either lands entirely inside
  the marking or factors algebraically through the embedding.
  In the first case it vanishes on relative cohomology.
  Applying integral excision after every finite enlargement proves
  exact agreement of the two intrinsic filtrations.

`Ready` records integral fullness, rationality of the bottom
weight, and complementarity. The mixed structure and its
polarizable diagonal grades are constructed from these data.

</details>

<a name="periodboundaryagreement"></a>

<details>
<summary>Transfer through an integral equivalence · <code>PeriodBoundaryAgreement</code></summary>

[Lean source](../PeriodBoundaryAgreement.lean) · [Supporting files](../PeriodBoundaryAgreement/)

The file [`PeriodBoundaryAgreement/Theorem.lean`](../PeriodBoundaryAgreement/Theorem.lean) compares two affine presentations over the same smooth base. A continuous family of maps of the relative pairs must induce isomorphisms on integral homology in degree one, and its restriction on every reduced complex fiber must come from an algebraic map. Each fiber must carry the intrinsic mixed structure of [`PeriodBoundaryRelative`](#periodboundaryrelative).

`reads` proves exact equality on both filtrations for the comparison of the Betti spaces. It uses strictness of the resulting morphism of rational mixed Hodge structures. `result` transfers a graded-polarizable system realizing the intrinsic filtrations, with both admissibility tests, in either direction. It needs no algebraic inverse for the map of fibers.

`SharpPeriods.BoundaryAgreement.verified : SharpPeriods.BoundaryAgreement.Claims` certifies the equivalence.

</details>

<a name="periodboundarydeligne"></a>

<details>
<summary>Identification by morphisms of mixed Hodge structures · <code>PeriodBoundaryDeligne</code></summary>

[Lean source](../PeriodBoundaryDeligne.lean) · [Supporting files](../PeriodBoundaryDeligne/)

`SharpPeriods.BoundaryDeligne.verified : SharpPeriods.BoundaryDeligne.Claims` gives existence and uniqueness of the mixed structure on the degree-one Betti cohomology of a finite type affine complex pair whenever every irreducible component off the marking has rational function field in one variable. It also gives uniqueness for any algebraically closed marking whose two probe spaces satisfy `BoundaryRelative.Ready`.

`Functorial` requires that every finite enlargement of the marking admit a rational mixed Hodge structure with two types of morphisms. Forgetting the extra points must map to the proposed structure. Every algebraic map from a punctured affine line with finitely many marked points into the enlarged pair must pull back to the line's mixed structure. That structure is computed from loops and logarithmic differentials in [`PeriodDeligneLineHodge`](deligne.md#perioddelignelinehodge). This test imposes no weight range, Hodge numbers or Tate condition on the proposed structure. It requires no particular diagram of smooth resolutions.

`Enlarging` first specializes the simultaneous geometric theorem over the complex point. It then splits integral singular chains supported on two disjoint closed sets. For an arbitrary closed marking enlarged by a disjoint closed discrete set, the map on integral homology is injective and complex cohomology pulls back surjectively in every positive degree. `Theorem` uses strictness of mixed Hodge morphisms to lift each weight and Hodge step to every finite enlargement. The line tests imply that the steps lie inside the constructed steps. Strictness of the identity gives equality.

The intrinsic structures satisfy the required functoriality. Any independent theory supplying these morphisms and the computed punctured-line structures must give precisely the same filtrations. This criterion does not construct that theory on general schemes.

</details>

<a name="periodboundarycurvehodge"></a>

<details>
<summary>Identification with Deligne's mixed structures on affine curves · <code>PeriodBoundaryCurveHodge</code></summary>

[Lean source](../PeriodBoundaryCurveHodge.lean) · [Supporting files](../PeriodBoundaryCurveHodge/)

`Line` constructs a smooth projective compactification for each punctured line and compares its marked relative cohomology via the actual homeomorphism to the affine scheme. The periods of regular units span the explicit first Hodge step. The endpoint classes vanish under restriction to absolute cohomology. These inclusions prove that the inverse Betti comparison is a morphism of mixed structures. Strictness gives both inclusions in the forward direction and equality for every step, for every compactification.

`Theorem` proves that the independently constructed `DeligneCurves.mixed` on any affine algebraic curve satisfies the functoriality tests of `BoundaryDeligne`. It follows that whenever the elementary intrinsic structure exists it agrees exactly with this compactification and modification construction. The proof applies to arbitrary algebraic markings. The last dimension lemma proves that a union of irreducible components that are points or rational curves has scheme dimension at most one.

`SharpPeriods.BoundaryCurveHodge.verified : SharpPeriods.BoundaryCurveHodge.Claims` records the compactification, functoriality, rational case and dimension bound. The comparison in degree one is equality of the entire rational mixed structure. It concerns the curve construction in [`PeriodDeligneCurves`](deligne.md#perioddelignecurves).

</details>

<a name="periodboundaryfiberhodge"></a>

<details>
<summary>Deligne comparison on the unreduced scheme fiber · <code>PeriodBoundaryFiberHodge</code></summary>

[Lean source](../PeriodBoundaryFiberHodge.lean) · [Supporting files](../PeriodBoundaryFiberHodge/)

`reduction` is a morphism from the spectrum of the algebra of functions on the reduced complex fiber to the original scheme-theoretic fiber. It is a closed immersion surjective on the underlying scheme points. The proof uses the constant-base relations, the identification on complex points and the Jacobson property. The two spaces have the same Krull dimension, and the inverse Betti comparison on the actual pair is exactly pullback by this morphism.

When the scheme fiber has dimension at most one, `agrees` proves equality on both filtrations in every degree under the canonical integral comparison. No smoothness, reducedness or rationality of this fiber is required. In degree one, `exact'` identifies the intrinsic computation on any ready reduced affine pair with the Deligne filtrations on the original scheme fiber.

`SharpPeriods.BoundaryFiberHodge.verified : SharpPeriods.BoundaryFiberHodge.Claims` also gives the dimension bound automatically when all reduced irreducible components are points or rational curves.

</details>

<a name="periodboundarycartesian"></a>

<details>
<summary>Change of scheme presentation · <code>PeriodBoundaryCartesian</code></summary>

[Lean source](../PeriodBoundaryCartesian.lean) · [Supporting files](../PeriodBoundaryCartesian/)

`SharpPeriods.BoundaryCartesian.verified : SharpPeriods.BoundaryCartesian.Claims` compares two ways of restricting a relative family to the same smooth base.

* `Transfer` works with a Cartesian square of schemes and inverse-image equality of the marked sets on complex points. The fiber map is an actual scheme isomorphism. Pullback preserves the Deligne filtrations for the actual relative cohomology of curves. Strictness and surjectivity give equality of the two images.
* `Theorem` compares an iterated restriction with a single restriction. Commutation on the relative topological pairs gives the exact identity on singular cohomology. Transport of the integral system then preserves graded polarizations, both filtrations, the variation conditions and both disc tests.

The assertion concerns stable restrictions. The marked schemes need only agree as sets of complex points. The transfer of the Deligne flags uses the dimension bound in `BoundaryCurveSystem.Realizes`.

</details>

## Spreading a normalization over the base

The [normalization over the generic field](#periodboundaryparameter) uses a rational function field in one variable. Follow the [finite coefficient argument](#periodboundaryspreading) to obtain a family on an open, then the [stratification for reducible fibers](#periodboundaryspreadunion).

<a name="periodboundaryparameter"></a>

<details>
<summary>Rationality of the geometric generic fiber · <code>PeriodBoundaryParameter</code></summary>

[Lean source](../PeriodBoundaryParameter.lean) · [Supporting files](../PeriodBoundaryParameter/)

[Theorem.lean](../PeriodBoundaryParameter/Theorem.lean) gives `SharpPeriods.BoundaryParameter.verified : Claims`. Over an arbitrary algebraically closed field, an affine integral finite-type ring with rational function field has a finite birational normalization by a punctured affine line. This algebraic result applies to the reduction of the geometric generic fiber of a complex affine family. If the marking does not contain that entire fiber, there are algebraic data of the form used by [BoundaryAffine](#periodboundaryaffine). This includes the unit ideal, giving absolute cohomology.

[Coordinate.lean](../PeriodBoundaryParameter/Coordinate.lean) generalizes the polynomial proof in [DeligneRationalExistence](deligne.md#perioddelignerationalexistence) to a variable ground field. [Conductor.lean](../PeriodBoundaryParameter/Conductor.lean) uses integrality of the inverse factors at all punctures to prove finiteness. [Marking.lean](../PeriodBoundaryParameter/Marking.lean) constructs a nonunit conductor element divisible by an element of the marking ideal and splits its zero set. Unit and equality tests on this set supply the collision and marking data.

The conclusion here is over the indicated field. Obtaining uniform data over an open subset of the original base requires a separate spreading argument.

</details>

<a name="periodboundarybranches"></a>

<details>
<summary>Rational components of an affine fiber · <code>PeriodBoundaryBranches</code></summary>

[Lean source](../PeriodBoundaryBranches.lean) · [Supporting files](../PeriodBoundaryBranches/)

`SharpPeriods.BoundaryBranches.verified : Claims` supplies the simultaneous
algebraic normalization data over an algebraically closed geometric fiber.
`Good` requires that every minimal-prime quotient have fraction field a
rational function field in one variable over the ground field, and that the
given relative ideal be nonzero on each such component. This permits
singularities, intersections, and arbitrary nilpotent structure on the
original fiber.

* Minimal-prime incomparability yields a function on the reduced
  fiber supported on a single component. The conductors from
  [BoundaryParameter](#periodboundaryparameter) are
  multiplied by these functions. Auxiliary marks contain the
  resulting zeros and the inverse image of the relative marking.
* The intersection of the kernels is nil by the minimal-prime
  decomposition of the nilradical. Coefficient tests in a field
  supply the remaining simultaneous data of
  [BoundaryAtlas](#periodboundaryatlas).
* A semilinear isomorphism matches the minimal primes, their
  function fields, and the closed relative subsets.
  [BoundaryLefschetz](#periodboundarylefschetz) thus
  transfers tests on all complex fibers to an arbitrary geometric
  generic fiber of the indicated cardinality.

This result constructs the generic algebraic data. A separate
spreading argument is needed for moving families.

</details>

<a name="periodboundaryaffine"></a>

<details>
<summary>An algebraic criterion for a family of rational curves · <code>PeriodBoundaryAffine</code></summary>

[Lean source](../PeriodBoundaryAffine.lean) · [Supporting files](../PeriodBoundaryAffine/)

[Theorem.lean](../PeriodBoundaryAffine/Theorem.lean) gives `SharpPeriods.BoundaryAffine.verified : Claims`. Start with an affine family `Spec R → Spec A` and the closed marking cut out by an ideal of `R`. Pull back to any smooth quasi-compact base `S`. On a proper surjective étale cover `Spec B → S`, give finite algebraic data for the normalization. The result `Ready` concerns the actual pair on `S`. It provides local products, graded-polarizable rational mixed filtrations in relative degree one, and both disc tests for every regular perverse realization. Its fiber filtrations agree with every intrinsic presentation of the reduced affine fiber.

[Conditions.lean](../PeriodBoundaryAffine/Conditions.lean) describes the data. There is a finite ring map from `B ⊗[A] R` to the punctured line ring, with nil kernel. A conductor element vanishes exactly above the auxiliary marks. This follows from two divisibilities by the marking polynomial and its power. The relative marking lies there as well. Unit and equality tests on values at the auxiliary sections control collisions and membership in the relative marking. The empty marking gives absolute cohomology.

[Fiber.lean](../PeriodBoundaryAffine/Fiber.lean) identifies the twice pulled-back family with the tensor product model and gives a common ring for each fiber. [Presentation.lean](../PeriodBoundaryAffine/Presentation.lean) and [Models.lean](../PeriodBoundaryAffine/Models.lean) construct the needed topological and algebraic comparisons. The ring of the fiber is the quotient by the radical of the extended maximal ideal of its base point. The result then follows by [forgetting the labels](#periodboundaryrational).

</details>

<a name="periodboundaryatlas"></a>

<details>
<summary>An algebraic certificate for simultaneous normalization · <code>PeriodBoundaryAtlas</code></summary>

[Lean source](../PeriodBoundaryAtlas.lean) · [Supporting files](../PeriodBoundaryAtlas/)

`SharpPeriods.BoundaryAtlas.verified : Claims` gives the intrinsic mixed
variation in relative degree one on a smooth base change of an affine
pair. The input includes a proper surjective étale cover on which the
normalization is described by the algebraic `Data`.

* `Branches` uses finite maps from moving marked punctured lines.
  Their joint kernel is nil, so every complex point is covered.
  Each conductor vanishes on all other components. On its own
  component its zeros are exactly the marked sections. Relations on
  the labels remain constant by unit tests.
* `Pinching` proves that these tests detect all actual identifications
  and the given relative subset. It builds a proper surjective
  topological pinching with the specified labeled relations.
* `Theorem` identifies the intersection of the specialized kernels
  with the geometric reduced fiber ideal. Finite generation and the
  conductor give finiteness and birationality onto each closed image
  after specialization. [BoundaryUnion](#periodboundaryunion)
  then descends the cohomology, its two filtrations, and both
  meromorphic-disc conditions.

`Ready` records the local topological products, the mixed variation,
and its agreement with the intrinsic subspaces on the actual reduced
fibers. The statement has algebraic certificate hypotheses on the
finite cover.

</details>

<a name="periodboundaryspreading"></a>

<details>
<summary>Spreading the normalization and the markings · <code>PeriodBoundarySpreading</code></summary>

[Lean source](../PeriodBoundarySpreading.lean) · [Supporting files](../PeriodBoundarySpreading/)

[Theorem.lean](../PeriodBoundarySpreading/Theorem.lean) gives `SharpPeriods.BoundarySpreading.verified : Claims`. Given a complex affine family of finite type over a domain and [algebraic normalization data](#periodboundaryaffine) in a field extending the base ring, some **finite** set of coefficients suffices. Every base-flat subalgebra of that field containing those coefficients admits normalization data for the family. The original family need not be flat.

[Basis.lean](../PeriodBoundarySpreading/Basis.lean) controls the kernel. One denominator kills the base torsion of the family ring. Once that denominator is invertible in a flat ring, every embedding of that ring remains injective after tensoring with the family ring. This lets nilpotence over the field descend without separate bounds on exponents.

[Line.lean](../PeriodBoundarySpreading/Line.lean) spreads the marking, the poles and regular functions. [Morphism.lean](../PeriodBoundarySpreading/Morphism.lean) descends the homomorphism. [Conductor.lean](../PeriodBoundarySpreading/Conductor.lean) certifies finiteness and the conductor property by a finite spanning family and its multiplication tables for the parameter and the inverse pole factors. [Theorem.lean](../PeriodBoundarySpreading/Theorem.lean) adds all equality, unit and divisibility tests. The filter `large` is simply a way to express that a finite set of field elements suffices.

</details>

<a name="periodboundarygeneric"></a>

<details>
<summary>Generic admissibility for rational affine curve families · <code>PeriodBoundaryGeneric</code></summary>

[Lean source](../PeriodBoundaryGeneric.lean) · [Supporting files](../PeriodBoundaryGeneric/)

[Theorem.lean](../PeriodBoundaryGeneric/Theorem.lean) gives `SharpPeriods.BoundaryGeneric.verified : Claims`. Let `Spec R → Spec A` be a family of complex affine schemes of finite type. Assume `A` is integral and the **reduction of the geometric generic fiber** is integral with one-variable rational function field. Choose finitely many closed markings, none containing the whole geometric generic fiber.

On a single nonempty dense smooth principal open of `Spec A`, absolute degree-one cohomology and all the specified degree-one **relative** cohomologies have canonical Hodge and weight filtrations and flat rational graded polarizations. They pass both disc tests in every regular perverse realization. This holds on every further nonempty principal restriction, and the fiber filtrations agree with the intrinsic ones for every rational normalization chart of the reduced fiber. No smoothness or flatness of the input family, labeling, normalization, covering, geometric variation, or filtration is required.

[Cover.lean](../PeriodBoundaryGeneric/Cover.lean) realizes finitely many prescribed coefficients in an algebraic extension field in a flat affine ring that gives a finite étale surjective cover of a smooth principal open. [Theorem.lean](../PeriodBoundaryGeneric/Theorem.lean) combines [generic normalization](#periodboundaryparameter), [spreading](#periodboundaryspreading) and [algebraic descent for curves](#periodboundaryaffine). The precise conclusion `Holds` uses `BoundaryAffine.Ready` for the actual scheme pair pulled back to each indicated open.

The result allows singularities on every fiber. It requires geometric irreducibility of the reduced generic fiber and concerns a dense open. It does not assert an extension over the rest of the base or construct Saito's entire mixed Hodge module.

</details>

<a name="periodboundarylefschetz"></a>

<details>
<summary>Comparing geometric fibers with complex fibers · <code>PeriodBoundaryLefschetz</code></summary>

[Lean source](../PeriodBoundaryLefschetz.lean) · [Supporting files](../PeriodBoundaryLefschetz/)

The closed certificate is `SharpPeriods.BoundaryLefschetz.verified : SharpPeriods.BoundaryLefschetz.Claims`.

Take a map of finite-type complex algebras A → R and a geometric point of the base with algebraically closed field E of the same cardinality as ℂ. `closed` gives a complex point x of the base and an abstract isomorphism ℂ ≃ E. The reduced coordinate ring of the fiber over x is semilinearly isomorphic to the reduced coordinate ring of the fiber over E. The base and total-space comparisons can be required to respect prescribed finite lists of regular functions and complex coefficients. For any finite collection of ideals of R, the isomorphism carries their restrictions to one fiber onto their restrictions to the other.

* `Cardinals` bounds the size of finite-type algebras, their fraction fields and algebraic closures. Matching transcendence bases over the ring generated by finitely many rational and complex scalars gives the required field isomorphism.
* `Coefficients` controls ring maps by generators and permits switching the coefficient homomorphism while preserving finitely many elements. It uses finite generation of the relation ideal in a polynomial presentation.
* `Fiber` proves the same universal property in reduced rings for the tensor product fiber and the coordinate ring defined by vanishing at complex points.
* `Comparison` constructs inverse maps. `Theorem` uses finitely many ideal generators to preserve the chosen markings.

The field isomorphism generally differs from the structure map on other complex numbers. Its use is purely algebraic. It gives no comparison of analytic topology, periods or Hodge filtrations across fields.

</details>

<a name="periodboundarypoints"></a>

<details>
<summary>Mixed systems from rational complex fibers · <code>PeriodBoundaryPoints</code></summary>

[Lean source](../PeriodBoundaryPoints.lean) · [Supporting files](../PeriodBoundaryPoints/)

The closed certificate is `SharpPeriods.BoundaryPoints.verified : SharpPeriods.BoundaryPoints.Claims`.

Let A → R describe an affine family of finite type over ℂ, with finitely many ideals of R specifying closed markings. Assume that at **every complex point** of the base the reduced fiber is integral, its function field is a rational function field in one variable over ℂ, and each marking is a proper subset of the fiber. Singularity of the curve and nilpotents in the family are allowed. These are all the geometric hypotheses of `Test`.

`stratify` constructs a finite partition of the whole base into smooth affine locally closed strata satisfying the frontier condition. On each stratum the absolute pair and each marked relative pair are locally products. In degree one they have rational graded-polarizable mixed systems of weights 0 and 2 with algebraic filtration bundles in every regular perverse realization. Both disc conditions hold. A rational normalization chart exists in each fiber, and the two flags agree with the independently constructed flags for **every** such chart. No flag data, moving normalization, pole labels or chosen monodromy are inputs. `many` works simultaneously for a finite family over a common scheme and allows additional selectable stratum conditions.

The proof transports the rational function field and marking ideals across the semilinear ring isomorphism of [`PeriodBoundaryLefschetz`](#periodboundarylefschetz). It then uses the simultaneous induction of [`PeriodBoundaryStrata`](#periodboundarystrata) in the original complex family. The conclusion is intrinsic to each stratum. It does not identify a singular mixed Hodge module across strata, and it does not cover higher-genus curves or reducible fibers.

</details>

<a name="periodboundarystrata"></a>

<details>
<summary>Simultaneous smooth strata for rational affine curve families · <code>PeriodBoundaryStrata</code></summary>

[Lean source](../PeriodBoundaryStrata.lean) · [Supporting files](../PeriodBoundaryStrata/)

The closed certificate is `SharpPeriods.BoundaryStrata.verified : SharpPeriods.BoundaryStrata.Claims`.

`stratify` partitions the spectrum of a finite-type complex algebra into finitely many smooth affine locally closed strata with the frontier condition. On each stratum `Works` gives the full conclusion of `BoundaryAffine.Ready` for the absolute curve family and each of the specified relative markings. In particular the systems in degree one have rational graded-polarizable admissible flags that agree with the intrinsic fiber construction. The family may be singular and nonreduced. The input `Tests` requires integral rational reduction and proper markings after passage to each algebraically closed generic field of an integral finite-type test base.

`many` permits finitely many such affine families and a common finite-type complex scheme mapping to their bases. The same construction applies on any closed subset, simultaneously with other selectable conditions on the strata.

* `BaseChange` extends the specialization of rational parametrizations to integral test bases. Their maps need not be dominant.
* `Generic` spreads the finite algebraic data and descends the resulting flags and both disc conditions under a finite étale cover. All markings work on one principal open and every smaller principal open.
* `Theorem` applies the simultaneous generic construction on each integral site. Noetherian induction yields the frontier partition.

The degree-one flags are constructed stratum by stratum. The theorem does not give a variation across jumps of the Betti groups or a canonical mixed Hodge module on the ambient base.

</details>

<a name="periodboundaryspreadunion"></a>

<details>
<summary>Admissibility for families of reducible rational curves · <code>PeriodBoundarySpreadUnion</code></summary>

[Lean source](../PeriodBoundarySpreadUnion.lean) · [Supporting files](../PeriodBoundarySpreadUnion/)

`SharpPeriods.BoundarySpreadUnion.verified : Claims` gives a finite
smooth affine frontier stratification of the base. On each stratum
it constructs the graded-polarizable mixed variation of **actual
relative singular cohomology in degree one**, with both
meromorphic-disc conditions. The filtrations agree on every fiber
with the intrinsic ones from
[BoundaryCanonical](#periodboundarycanonical).

For affine finite-type complex algebras `A → R`, the input `Points`
tests only the ordinary complex fibers. On **each** irreducible
component its function field must be rational of transcendence
degree one, and none of the finitely many specified closed
markings may contain the component. Singularities and intersections
of the components are allowed. Empty fibers and nonreduced
equations are allowed. The conclusion includes absolute cohomology
and all the given markings on the same partition.

* `Open` spreads the individual conductors, evaluations, and
  finite maps. It treats the cross-component equalities and
  separating units simultaneously. Clearing torsion before
  finite étale extension preserves joint detection of nilpotents.
  The result is the input to
  [BoundaryAtlas](#periodboundaryatlas).
* `Theorem` applies
  [BoundaryBranches](#periodboundarybranches)
  to convert ordinary complex-point tests to tests over the
  algebraic closures of generic function fields. Common principal
  opens and Noetherian induction give the frontier partition.
  `many` handles a finite list of families, pullbacks to another
  base, and auxiliary selectable conditions, using the more
  general field tests.

This is a geometric construction of the two-step variation.
It assumes neither a labeled normalization nor an admissible
filtration. It does not construct Saito's mixed Hodge category
or assert an identification with an independently supplied Hodge
filtration.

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

* `Support` proves that every prime missing `V` lies on this
  locus, that its marking contains no component, and that this
  last property persists under flat base change by going down.
  A surjection with kernel contained in every prime outside the
  marking preserves the rational function field condition there.
* `Theorem` proves these comparisons for the relevant tensor
  products and reductions. `SharpPeriods.BoundarySupport.verified
  : Claims` gives the simultaneous normalization data over a
  geometric generic field after deleting the wholly marked
  components.

`Off` places **no** condition on the function fields of components
contained in the marking. The statement here concerns algebraic
supports. Transfer of the relative cohomology requires excision.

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

`SharpPeriods.BoundaryOff.verified : Claims` gives a common finite
smooth affine frontier stratification for any finite list of
finite-type complex affine families of closed pairs pulled back to
a common finite-type base. It needs the rational function field
test on complex fibers **in the image of the specified parameter
map**. The test only applies to components meeting the complement
of the marking. Components contained entirely in the marking may be
arbitrary. The other components must have function field
isomorphic to the rational function field in one variable.

`Ready` supplies a graded-polarizable variation and both disc
conditions on the actual degree-one relative singular cohomology of
each pulled-back family. `Explained` identifies its two filtrations
by the transfer through the closed immersion of the surviving
components. The explicit normalization calculations are those of
[BoundaryDeleting](#periodboundarydeleting) and
[BoundaryAtlas](#periodboundaryatlas).

The proof first constrains a semilinear specialization to come
from the parameter family. It then uses
[BoundarySupport](#periodboundarysupport)
over each integral site of the base. The generic-open constructions
are combined with the algebraic stratification for homological
stability of the entire original pair. Pointwise integral
excision transfers the filtrations and admissibility.
`many` allows unrelated families, an arbitrary closed subset of the
base, and auxiliary selectable conditions on the strata.

For absolute cohomology include the unit ideal among the markings.
That choice requires rationality on every component.

</details>

<a name="periodboundaryintrinsic"></a>

<details>
<summary>Admissibility on the original affine pair · <code>PeriodBoundaryIntrinsic</code></summary>

[Lean source](../PeriodBoundaryIntrinsic.lean) · [Supporting files](../PeriodBoundaryIntrinsic/)

`SharpPeriods.BoundaryIntrinsic.verified : SharpPeriods.BoundaryIntrinsic.Claims` gives simultaneous smooth affine strata satisfying the frontier condition. In `many` the base may be a quasi-compact scheme locally of finite type over the complex numbers. There are finitely many families, each obtained by a specified map from that base to an affine family. On each reduced complex fiber in the image, every irreducible component meeting the complement of the closed marking must have function field isomorphic over the complex numbers to the rational function field in one variable. Fully marked components have no dimension or rationality restriction. The case of empty marking gives absolute cohomology. `affine_pairs` specializes to finitely many markings on one affine family.

On every piece, `Realized` includes stability of the original relative integral system, an algebraic graded-polarizable mixed variation in degree one and both disc tests. `Canonical` identifies the weight and Hodge subspaces of this variation for **every** integer index with the pullbacks of `BoundaryRelative.Ready.mixed` on the original reduced fibers. The weight centers are 0 and 2. The two flags are unique subject to this fiberwise identification. See [`PeriodBoundaryRelative`](#periodboundaryrelative) for the intrinsic line probes and their functoriality.

`Fibers` constructs the surjective ring map between the two reduced fibers after removing components supported inside the marking. It covers all unmarked complex points. `Theorem` checks a commuting square of maps of topological pairs. It compares the cohomology pullback in integral excision with the one in the intrinsic probe construction, and applies the common stratification from [`PeriodBoundaryOff`](#periodboundaryoff). No chosen normalization, product presentation, ordering or independent mixed flags enter the statement. The theorem concerns the smooth pieces of the base, with no assertion of nearby cycles across transitions between pieces.

</details>

<a name="periodboundaryisolated"></a>

<details>
<summary>Isolated points in a relative subset · <code>PeriodBoundaryIsolated</code></summary>

[Lean source](../PeriodBoundaryIsolated.lean) · [Supporting files](../PeriodBoundaryIsolated/)

`SharpPeriods.BoundaryIsolated.verified : SharpPeriods.BoundaryIsolated.Claims` proves that adding finitely many isolated points to any closed marking induces an isomorphism on integral relative homology in all positive degrees. It also identifies the two intrinsic mixed flags in degree one on finite-type affine complex pairs, whenever the enlarged pair has the probe splitting.

The proof splits singular chains over the added clopen set and its complement, then contracts chains on the discrete summand. On cohomology the inverse image along the isomorphism is unique. Applying the probe test to common finite enlargements identifies both flags. Degree zero can change and is deliberately excluded.

</details>

<a name="periodboundarypointbranches"></a>

<details>
<summary>The geometric component test with isolated points · <code>PeriodBoundaryPointBranches</code></summary>

[Lean source](../PeriodBoundaryPointBranches.lean) · [Supporting files](../PeriodBoundaryPointBranches/)

`SharpPeriods.BoundaryPointBranches.verified : SharpPeriods.BoundaryPointBranches.Claims` allows a surviving component to be a point or have rational function field in one variable. On a finite-type affine complex scheme this is tested by maximality of the minimal prime or an isomorphism of its fraction field with `RatFunc ℂ`.

The transfer theorem tests complex fibers over the image of a specified affine base map. In the geometric extension it enlarges the marking by the closed subset defined by the intersection of minimal primes admitting a compatible embedding of their quotient into the extension field. Every point component is included. Each remaining geometric component has a rational function field in one variable. See [the component test](#periodboundarybranches).

This is an algebraic construction. Flatness ensures that the corresponding generic primes contract to minimal primes. The specialization of the added locus to isolated point sets requires a separate argument.

</details>

<a name="periodboundarypointlocus"></a>

<details>
<summary>Separating the added point components · <code>PeriodBoundaryPointLocus</code></summary>

[Lean source](../PeriodBoundaryPointLocus.lean) · [Supporting files](../PeriodBoundaryPointLocus/)

`SharpPeriods.BoundaryPointLocus.verified : SharpPeriods.BoundaryPointLocus.Claims` gives a common principal open of an integral affine base, independent of the choice of marking. In every reduced complex fiber over this open, the auxiliary closed locus of [`PeriodBoundaryPointBranches`](#periodboundarypointbranches) is finite and open. Adding it to any marking adds only finitely many isolated points.

For each selected minimal prime, the corresponding quotient embeds into a field algebraic over the base ring. `Separation` uses polynomial relations for each of a finite set of generators. An additional element separates this minimal prime from all others. Its relation has nonzero constant coefficient. Inverting a finite product of nonzero coefficients makes the specialized coordinates range over finite root sets and makes the component an open subset of its fiber.

`Theorem` applies this to an individual finite-type affine complex pair. The hypothesis allows points and rational curves outside the marking, with no restriction on components inside it. The result is a unique degree-one mixed Hodge structure compatible with line probes and forgetting additional marks, and vanishing of complex relative cohomology in all higher degrees.

</details>

<a name="periodboundaryrebase"></a>

<details>
<summary>Changing the affine base and the relative subset · <code>PeriodBoundaryRebase</code></summary>

[Lean source](../PeriodBoundaryRebase.lean) · [Supporting files](../PeriodBoundaryRebase/)

`Marks` removes finitely many isolated points from an enlarged marking in a stable family. The geometric map is the identity on the ambient space. In degree one the integral map is invertible by [`PeriodBoundaryIsolated`](#periodboundaryisolated). The reduced fiber comparisons commute with this map, so both intrinsic filtrations survive the change.

`Theorem` constructs the reduced-fiber map under algebraic base change. It proves surjectivity on coordinate rings, identifies its action on points with Cartesian projection and checks the markings. This gives a `BoundaryRelative.Peel` and hence transfers readiness of the fiber. The proper map on total pairs gives comparison on the full Betti local systems. `rebase` recovers the realization of the original affine pair over the given test base.

`SharpPeriods.BoundaryRebase.verified : SharpPeriods.BoundaryRebase.Claims` combines both operations. It requires stability on the two pairs with the original marking and a realization on the enlarged pair. It does not prescribe flags on the fibers of the original pair.

</details>

<a name="periodboundarypointspread"></a>

<details>
<summary>Generic affine pairs of rational curves · <code>PeriodBoundaryPointSpread</code></summary>

[Lean source](../PeriodBoundaryPointSpread.lean) · [Supporting files](../PeriodBoundaryPointSpread/)

`A` and `R` are finite type complex algebras, with a fixed morphism `Spec R → Spec A` and a closed marking cut out by `I`. `C` is an integral affine test base mapping to `Spec A`. `Generic` is a condition on the base change of `R` to an algebraic closure of the fraction field of `C`. Each irreducible component meeting the complement of the marking must be a point or have rational function field in one variable. Entirely marked components are unrestricted.

`Transfer` arranges relative Betti stability after shrinking and carries higher-degree vanishing through the finite étale cover, the removal of wholly marked components, the change of marking by isolated points and the change of base. `openAt` constructs a nonempty smooth principal open on which `BoundaryDegrees.All` holds, also on every smaller nonempty principal open. Degree one has graded-polarizable mixed flags identified on the actual reduced fibers. Relative cohomology in degree zero has type (0,0), and all higher degrees vanish. The systems satisfy both disc conditions for every corresponding regular realization. The conclusion is generic in the integral base.

`SharpPeriods.BoundaryPointSpread.verified : SharpPeriods.BoundaryPointSpread.Claims` also proves that the pointwise complex fiber condition implies `Generic`. The generic construction itself requires no condition on the exceptional complex fibers and takes no flags or period presentations as input.

</details>

<a name="periodboundaryrationalopen"></a>

<details>
<summary>Geometric generic rational components · <code>PeriodBoundaryRationalOpen</code></summary>

[Lean source](../PeriodBoundaryRationalOpen.lean) · [Supporting files](../PeriodBoundaryRationalOpen/)

`SharpPeriods.BoundaryRationalOpen.verified : SharpPeriods.BoundaryRationalOpen.Claims` proves that having rational curve or point components outside the marking on the geometric generic fiber is equivalent to the same property on all complex fibers over some nonempty principal open.

`normalized` uses the finite collection of specialized birational maps and their kernels to identify the minimal primes. `descends` passes through a quotient that covers all points off the marking. `Fits.restore` restores points added to the marking. If only finitely many points of a prime component meet the complement, the Nullstellensatz makes this component a point. The reverse implication preserves the marking by semilinear specialization in the prescribed open.

Fully marked components need not satisfy the rationality condition. This result does not require an upper bound on their dimension.

</details>

<a name="periodboundaryrationalcurves"></a>

<details>
<summary>Admissible mixed systems of affine rational curves · <code>PeriodBoundaryRationalCurves</code></summary>

[Lean source](../PeriodBoundaryRationalCurves.lean) · [Supporting files](../PeriodBoundaryRationalCurves/)

`SharpPeriods.BoundaryRationalCurves.verified : SharpPeriods.BoundaryRationalCurves.Claims` groups three results.

* `affine` treats a finite list of arbitrary ideals of the total algebra of an affine family. In the reduced complex fiber, each minimal prime meeting the complement of a given marking must be maximal or have a component with rational function field in one variable.
* `joint` allows different affine families and different parameter maps from a common finite type test scheme. Only the fibers reached by those maps have to pass the component test. The frontier partition works simultaneously for the whole finite family and for all cohomological degrees.
* `realize` concerns an already accepted degree-one realization on a smooth base with a Betti link to the geometric pairs. If the component test and recognition of its filtrations hold on a Zariski dense open, it satisfies both disc conditions on the whole smooth base.

The first two assertions construct the filtrations and their graded polarizations without a flag hypothesis. `BoundaryDegrees.All` identifies the degree-one flags with the intrinsic mixed flags of the actual reduced affine pair. Degree zero has type (0,0), and higher degrees vanish. The degree-one construction includes the relative graph classes of singular curves. The pair can have whole components inside its marking, with no rationality or dimension constraint on those components. Absolute cohomology uses the unit ideal as marking.

In the third assertion, recognition can use the computed flags directly or an independent rational mixed structure compatible with finite additional markings and algebraic maps from punctured marked lines. The comparison uses the given link and the specified flags. It does not identify an arbitrary unrelated mixed structure from the Betti local system alone. The theorem proves the two local disc tests of `BoundaryMixed.Both`, without asserting an existence theorem for general algebraic mixed Hodge modules.

</details>

## Stratified families and their limits

Check the [scheme-fiber hypothesis](#periodboundarychartmodel) before using the [limit theorem](#periodboundarycurvelimits). The entire fiber has dimension at most one, and components meeting the unmarked locus must be points or rational curves. The limit on a stratum need not describe the cohomology of a degenerate fiber in another stratum.

<a name="periodboundarydimension"></a>

<details>
<summary>Generic dimension and actual scheme fibers · <code>PeriodBoundaryDimension</code></summary>

[Lean source](../PeriodBoundaryDimension.lean) · [Supporting files](../PeriodBoundaryDimension/)

`SharpPeriods.BoundaryDimension.verified : SharpPeriods.BoundaryDimension.Claims` relates Krull dimension of the geometric generic affine algebra to dimension of the complex scheme fibers, over a finite type integral affine base.

* `Normalization` spreads a finite polynomial projection of the generic algebra. It records integral equations only for a finite set of algebra generators. A single denominator makes the tensor test injective on the flat auxiliary bases containing the needed coefficients. This preserves the monic equations.
* `Theorem` uses a finite étale cover and the specialized integral equations to bound dimensions on a dense principal open. It proves the converse using the semilinear comparison of a complex fiber and the reduced geometric generic algebra. The dimension of the unreduced fiber is the same as that of its reduction.

`attains` gives a complex fiber of the geometric generic dimension in every nonempty principal open. The statements include empty fibers and arbitrary finite upper bounds on dimension.

</details>

<a name="periodboundarychartmodel"></a>

<details>
<summary>Intrinsic test for a relative rational curve · <code>PeriodBoundaryChartModel</code></summary>

[Lean source](../PeriodBoundaryChartModel.lean) · [Supporting files](../PeriodBoundaryChartModel/)

`SharpPeriods.BoundaryChartModel.verified : SharpPeriods.BoundaryChartModel.Claims` gives an affine model after every affine base change of an affine family morphism. The marking is the actual inverse image on complex points.

`At p i x` requires the scheme fiber to have Krull dimension at most one. It also requires each integral closed affine subscheme meeting the unmarked locus to be a point or to have rational function field. `iff_model` proves that, in any of the models, this second test reduces to the minimal primes of the reduced fiber outside the marking. Thus marked components may have higher genus. `whole_iff` and `wholly` show that, if all integral components are points or rational curves, the dimension bound follows.

The equivalence uses the complex Nullstellensatz, the dichotomy between minimal and maximal primes in dimension one, and factorization of reduced closed subschemes through a surjective closed immersion. No presentation or normalization of the individual components is needed as input.

</details>

<a name="periodboundaryvanish"></a>

<details>
<summary>Higher cohomology of the surviving rational curves · <code>PeriodBoundaryVanish</code></summary>

[Lean source](../PeriodBoundaryVanish.lean) · [Supporting files](../PeriodBoundaryVanish/)

`SharpPeriods.BoundaryVanish.verified : SharpPeriods.BoundaryVanish.Claims` proves that complex relative cohomology in degrees at least two vanishes for the affine pairs of [`PeriodBoundaryIntrinsic`](#periodboundaryintrinsic). It applies both to an individual pair and to the actual topological pair in each scheme fiber satisfying `BoundaryOff.At`.

The proof removes fully marked components by integral excision. On the remainder, simultaneous normalization and added marks identify the relative cohomology with a finite product of punctured-line groups. Those groups vanish in these degrees by the de Rham computation on marked lines. Removing the extra finite marks is harmless in degrees at least two, and the reduction to the ordinary complex fiber is by the cohomology pullback of a homeomorphism of pairs.

The vanishing statement concerns complex cohomology. It does not assert that integral homology has no torsion.

</details>

<a name="periodboundarydegrees"></a>

<details>
<summary>Simultaneous results in every degree · <code>PeriodBoundaryDegrees</code></summary>

[Lean source](../PeriodBoundaryDegrees.lean) · [Supporting files](../PeriodBoundaryDegrees/)

`SharpPeriods.BoundaryDegrees.verified : SharpPeriods.BoundaryDegrees.Claims` constructs one smooth affine stratification with the frontier condition for finitely many affine families on a common quasi-compact base locally of finite type over the complex numbers. The hypothesis concerns only the irreducible components of reduced complex fibers meeting the complement of a marking. Their function fields must be rational in one variable. One may include the empty marking to study absolute cohomology.

On each stratum, `All` gives stability of the original relative system, graded-polarizable mixed systems and both disc conditions in **all** cohomological degrees for every regular realization. In degree one it identifies the intrinsic integer-indexed flags. In degree zero the weight and Hodge type are zero. In higher degrees the complex cohomology vanishes on each fiber. The weight-zero system there is the trivial structure on a zero space. No claim about integral torsion is involved.

`Theorem` combines [`PeriodBoundaryIntrinsic`](#periodboundaryintrinsic), [`PeriodBoundaryVanish`](#periodboundaryvanish) and [`PeriodDeligneDegreeZero`](deligne.md#perioddelignedegreezero). The common partition is independent of the degree.

</details>

<a name="periodboundarycurvesystem"></a>

<details>
<summary>Admissible variations realizing Deligne's filtrations on the scheme fibers · <code>PeriodBoundaryCurveSystem</code></summary>

[Lean source](../PeriodBoundaryCurveSystem.lean) · [Supporting files](../PeriodBoundaryCurveSystem/)

`SharpPeriods.BoundaryCurveSystem.verified : SharpPeriods.BoundaryCurveSystem.Claims` applies to families of relative affine curves, with no choices of Hodge flags as input to its construction. `affine` assumes only that each irreducible component of each reduced complex fiber is a point or a rational curve. It permits arbitrary closed markings, singularities, disconnected fibers, empty pairs and nonreduced scheme structure. `joint` permits distinct affine parameter maps on a common base. In this version every reached fiber has dimension at most one and the curve components inside its marking can have arbitrary genus.

Both versions give one finite frontier stratification for all the families, all markings in the finite list, and every cohomological degree. On each piece `Concludes` supplies relative Betti stability and a graded-polarizable mixed variation satisfying both meromorphic-disc conditions in every degree. `exact'` says exactly what is identified. The integer-indexed weight and Hodge filtrations agree through the integral Betti comparison with `DeligneCurves.relative` on the original scheme fiber. The identification in degree one uses actual integration, finite modification and the strict morphism theorem. Degree zero has type (0,0) and higher degrees vanish.

`agreement` starts with an accepted system on a smooth base. A link identifies its local system with that of the pair. Agreement with the actual Deligne filtrations and the rational-component condition on a Zariski dense open give both disc conditions on the whole base. This assertion does not require the exceptional fibers to be curves.

The comparison is with the independently constructed mixed structures of [`PeriodDeligneCurves`](deligne.md#perioddelignecurves). Neither the local tests nor these comparisons assert a general derived mixed Hodge module direct image theorem.

</details>

<a name="periodboundaryrecognition"></a>

<details>
<summary>Admissibility of a given smooth realization from its ordinary fibers · <code>PeriodBoundaryRecognition</code></summary>

[Lean source](../PeriodBoundaryRecognition.lean) · [Supporting files](../PeriodBoundaryRecognition/)

`SharpPeriods.BoundaryRecognition.verified : SharpPeriods.BoundaryRecognition.Claims` applies to a smooth mixed system on any smooth algebraic base. The required link identifies its Betti system integrally with relative degree-one cohomology of a specified affine family pulled back by a map of bases. It can be the canonical link of a stable pullback.

On the complex points of a Zariski dense open, the irreducible components of the reduced affine fibers meeting the unmarked locus must have rational function field in one variable. On that open, the two filtrations must come from mixed structures compatible with forgetting finitely many marks and with maps from marked punctured lines. This is `Recognizes`. By `read_iff` it is equivalent, under the rationality condition, to matching the computed intrinsic weight and Hodge flags. The candidate variation may use any strictly increasing list of weight centers.

`dense` proves both disc conditions on the **entire** smooth base for any accepted realization of the given system. Neither rationality of the exceptional fibers nor recognition of their filtrations is required. `reached` also allows combining different affine recognition problems on open subsets by `BoundaryRestriction.dense`.

The proof identifies the original topological fiber, the rebased fiber and the reduced ring coordinates by functoriality of cohomology. It then constructs admissible mixed systems on smooth pieces of small affine neighborhoods, compares their actual flags and applies descent. Existence of the given smooth variation across exceptional fibers is an input here. [`PeriodBoundaryIntrinsic`](#periodboundaryintrinsic) supplies existence on strata without such an input.

</details>

<a name="periodboundarygenericsystem"></a>

<details>
<summary>Generic construction of admissible Deligne variations · <code>PeriodBoundaryGenericSystem</code></summary>

[Lean source](../PeriodBoundaryGenericSystem.lean) · [Supporting files](../PeriodBoundaryGenericSystem/)

`SharpPeriods.BoundaryGenericSystem.verified : SharpPeriods.BoundaryGenericSystem.Claims` applies to an affine family morphism of complex schemes, a closed marking and a morphism to its base from an integral affine scheme of finite type.

`Model` gives a test on the geometric generic algebra of any Cartesian affine model. Its Krull dimension must be at most one. Each minimal prime meeting the unmarked locus must give a rational function field in one variable or a point. The test is independent of the model. If all the minimal primes satisfy this condition, the dimension bound follows and the marking is arbitrary.

One denominator then suffices for smoothness of the restricted base, stability of the original Betti family, and admissible graded-polarizable mixed variations in all degrees, with pointwise agreement of both Deligne filtrations on the actual original scheme fibers. The same conclusion holds over each smaller nonempty principal open obtained by multiplying the denominator. Higher cohomology vanishes. The reverse implication of `iff_result` uses the geometric condition on the complex fibers included explicitly in `Result`.

`Theorem` also treats an existing accepted system. If a dominant integral affine family maps to its smooth base, identifies the Betti data and matches both flags on a principal open, the geometric generic test implies both disc conditions on the entire smooth base. The dominant map need not be finite.

</details>

<a name="periodboundarygeometricsystem"></a>

<details>
<summary>Admissible variations for relative affine rational curves · <code>PeriodBoundaryGeometricSystem</code></summary>

[Lean source](../PeriodBoundaryGeometricSystem.lean) · [Supporting files](../PeriodBoundaryGeometricSystem/)

`SharpPeriods.BoundaryGeometricSystem.verified : SharpPeriods.BoundaryGeometricSystem.Claims` constructs the mixed systems for actual families of schemes. Each family morphism is affine. Its source is of finite type over the complex numbers, its target is locally of finite type and the marking is a closed immersion. The simultaneous parameter space may be nonaffine and may map to different targets. The test is imposed only at the complex points reached by these maps.

* `Families` passes to an affine model on each integral site. It shrinks to a common principal open for the model and the original relative Betti family. The Cartesian comparison identifies the two filtrations on the actual scheme fibers. A finite product of denominators gives a simultaneous smooth frontier partition of any closed subset, compatible with any additional selectable condition.
* `Theorem` gives another application to an existing system. An accepted realization whose weight and Hodge filtrations agree with the relative Deligne filtrations on a dense Zariski open satisfies both disc conditions on its whole smooth base. `original` states this for the geometric pair itself. `dense` allows an integral Betti identification over a morphism of bases.

The construction on the strata supplies the variations, graded polarizations and both tests in every cohomological degree without filtration input. It proves vanishing above degree one. `BoundaryCurveSystem.exact'` identifies the filtrations pointwise after pullback by the canonical Betti comparison. The geometric hypothesis is `BoundaryChartModel.At`, equivalently the dimension and unmarked minimal-prime test of `BoundaryChartModel.iff_model`. The dense-open result requires the accepted variation and its agreement on the open.

</details>

<a name="periodboundarycurvelimits"></a>

<details>
<summary>Nearby mixed Hodge structures for relative affine rational curves · <code>PeriodBoundaryCurveLimits</code></summary>

[Lean source](../PeriodBoundaryCurveLimits.lean) · [Supporting files](../PeriodBoundaryCurveLimits/)

`SharpPeriods.BoundaryCurveLimits.verified : SharpPeriods.BoundaryCurveLimits.Claims` concerns an affine family morphism with source of finite type over the complex numbers and a closed marking. The test on a fiber requires dimension at most one. Every irreducible component meeting the complement of the marking must be a point or have a rational function field in one variable. Components contained in the marking may have positive genus.

* `fiber` identifies the Hodge types of the mixed structure constructed by `DeligneCurves` on the original relative cohomology. Only weights zero and two can occur, with Hodge types $(0,0)$ and $(1,1)$. The comparison uses the actual scheme fiber and allows nilpotents.
* `joint` constructs a simultaneous smooth frontier partition for finitely many families satisfying the test at all points reached by the parameter maps. In every degree each stratum has a graded-polarizable system with exactly the fiberwise Deligne flags. The relative cohomology vanishes in degrees at least two.
* `generic` starts from the same test on the geometric generic fiber over an integral affine parameter ring. It gives the pointwise test and the full conclusion over a dense principal open and every smaller nonempty principal open obtained by multiplying its denominator. The converse uses the pointwise test included in `Generic`.
* `given` applies without shrinking to an accepted smooth system if its fibers meet the test and both flags agree with those of `DeligneCurves`.

The constructed system works for every regular perverse realization of the same relative Betti family. `Result` proves both disc conditions. The relative monodromy filtration is the original weight filtration over both the rationals and the complex numbers. For every loop satisfying `RelativeBetti.Monodromy.Conclusion`, both the normalized logarithm and the difference $T^e-1$ square to zero, with the rank-dependent exponent $e$.

On a meromorphic disc the localized and intermediate differential extensions each have a unique weight filtration satisfying the corresponding test of `SaitoCurve`. In every unipotent chart the nearby gluing data exist uniquely. The limiting mixed structure has the original weights and is Hodge–Tate. These conclusions apply on the smooth strata constructed above. They do not identify nearby cohomology with the cohomology of a degenerate fiber in another stratum.

**Where to follow the proof**

1. [Moving rational curves](#periodboundarycurves) builds the variation from a labeled normalization. The [splitting criterion](#periodboundarysplitting) detects nontrivial extensions by ratios of differences of marked coordinates.
2. [Descent by trace](#periodboundarytrace) removes labels on proper surjective étale covers. [Generic affine pairs](#periodboundarypointspread) provides the geometric construction over a principal open.
3. [Comparison with Deligne's structures](#periodboundarycurvehodge) and [the scheme family theorem](#periodboundarygeometricsystem) identify both filtrations on each stratum. [The generic criterion](#periodboundarygenericsystem) explains the passage between geometric generic and complex fibers.
4. [The residue comparison](#periodboundarytransport) identifies the logarithm on the actual Betti stalk. [Hodge–Tate specialization](#periodboundarydiagonal) reduces the limit theorem to C1. The short weight range then forces the square of the logarithm to vanish.

</details>
