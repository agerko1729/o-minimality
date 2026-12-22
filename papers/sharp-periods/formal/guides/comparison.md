# Betti and de Rham comparison for pairs

[Guides by topic](../README.md#guides-by-topic) · [Module index](modules.md) · [Proof of Theorem 1.1](../../../../docs/SharpPeriods.md)

What identifies an integral of an algebraic form with the value of a section of the period bundle? Follow the [relative Betti system](#periodrelativebetti) through its [regular realization](#periodrelativebettirealization). Then follow an [original algebraic class](#periodalgebraicbundleactualsections) to the section that computes its values on cycles.

There are two different isomorphism questions. Does restriction to the stratum commute with the original direct image? Does integration identify the entire completed de Rham sheaf with the regular realization? The [base change](#periodrelativebettibasechange) and [intrinsic comparison](#periodalgebraicbundleactual) results give the respective hypotheses. For applications to scalar graphs, see [the presentation bounds](periods.md#periodrealized).

## Topics

Expand a module for selected results, hypotheses and source links. **Full note** links to the unabridged discussion. The Lean source specifies the complete hypotheses.

- [Relative Betti groups on strata](#relative-betti-groups-on-strata)
- [Direct images and their perverse layers](#direct-images-and-their-perverse-layers)
- [Computing Betti groups by smooth affine resolutions](#computing-betti-groups-by-smooth-affine-resolutions)
- [Local analytic comparison](#local-analytic-comparison)
- [Integration on a smooth affine scheme](#integration-on-a-smooth-affine-scheme)
- [Completed forms and independence of coordinates](#completed-forms-and-independence-of-coordinates)
- [Constructing the Gauss–Manin connection](#constructing-the-gaussmanin-connection)
- [Relative forms on a smooth affine diagram](#relative-forms-on-a-smooth-affine-diagram)
- [Finiteness and the arithmetic equations](#finiteness-and-the-arithmetic-equations)
- [Extension from coordinate lines](#extension-from-coordinate-lines)
- [Singular diagrams and completed classes](#singular-diagrams-and-completed-classes)
- [Geometric criteria for a perfect pairing](#geometric-criteria-for-a-perfect-pairing)
- [The intrinsic sheaf and the regular realization](#the-intrinsic-sheaf-and-the-regular-realization)
- [Original sections under change of base](#original-sections-under-change-of-base)

## Relative Betti groups on strata

Begin with [the local system on a stratum](#periodrelativebettilocal) and its tests in integral relative homology. [Stratification in all degrees](#periodrelativebettidegrees) lets you use one partition of the base throughout. The disc results concern local monodromy.

<a name="periodrelativebetti"></a>

<details>
<summary>Relative Betti cohomology on a stratum · <code>PeriodRelativeBetti</code></summary>

[Lean source](../PeriodRelativeBetti.lean) · [Supporting files](../PeriodRelativeBetti/)

Import `PeriodRelativeBetti` for `SharpPeriods.RelativeBetti.verified`.
Its type `Claims` in [`Result.lean`](../PeriodRelativeBetti/Result.lean) specifies the coefficient,
finiteness, local system, endpoint and comparison assertions.

**Spaces, coefficients and paths**

The pair in a scheme fiber is the analytic complex point space of the
scheme-theoretic fiber, relative to the image of the corresponding
fiber of the closed immersion. `Schemes.betti` uses Mathlib's
relative singular homology with complex coefficients. The integral
functor uses the same pair and the coefficient module ℤ. A class
travels along a path precisely when its two endpoint images in the
relative homology of the path pullback are equal.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodrelativebetti)

</details>

<a name="periodrelativebettilocal"></a>

<details>
<summary>The intrinsic relative Betti system on algebraic strata · <code>PeriodRelativeBettiLocal</code></summary>

[Lean source](../PeriodRelativeBettiLocal.lean) · [Supporting files](../PeriodRelativeBettiLocal/)

`SharpPeriods.RelativeBetti.Local.verified` combines an unconditional algebraic stratification theorem with a comparison theorem for a connection realizing the resulting sheaf.

**Unconditional conclusions**

For any finite list of morphisms of finite-type complex schemes with closed relative subschemes, `simultaneous` constructs a common partition of the base into smooth affine immersed strata, with the frontier condition. Every finite-type base change with image inside a single stratum satisfies `Conclusion`, in every degree. In particular this holds on the stratum itself. Separatedness, properness and smoothness of the input pairs are unnecessary.

[periodrelativebetti](#periodrelativebetti) · [periodrelativebettigeometric](#periodrelativebettigeometric) · [periodrelativebettidescent](#periodrelativebettidescent) · [periodrelativebettiimage](#periodrelativebettiimage) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodrelativebettilocal)

</details>

<a name="periodrelativebettilocalsystem"></a>

<details>
<summary>Local systems of relative Betti cohomology · <code>PeriodRelativeBettiLocalSystem</code></summary>

[Lean source](../PeriodRelativeBettiLocalSystem.lean) · [Supporting files](../PeriodRelativeBettiLocalSystem/)

`SharpPeriods.RelativeBetti.LocalSystem.verified` combines the rational derived image, its complex Betti system and the integral cohomology lattice. One algebraic partition works for every degree and every pair in a finite family. The conclusions hold after pullback along any morphism of finite-type schemes whose image lies in one piece. The direct image is taken **after** that base change.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodrelativebettilocalsystem)

</details>

<a name="periodrelativebettidescent"></a>

<details>
<summary>Integral descent for compatible product charts · <code>PeriodRelativeBettiDescent</code></summary>

[Lean source](../PeriodRelativeBettiDescent.lean) · [Supporting files](../PeriodRelativeBettiDescent/)

`SharpPeriods.RelativeBetti.Descent.verified` proves that the actual inclusion of any fiber into a pullback induces integral relative singular homology isomorphisms in every degree. The parameter space must be contractible and the pulled-back pair must have the finite product atlas of [PeriodRelativeBettiGeometric](#periodrelativebettigeometric). Once the atlas is given, the proof is purely topological.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodrelativebettidescent)

</details>

<a name="periodrelativebettimotion"></a>

<details>
<summary>Ambient isotopy of the complex plane · <code>PeriodRelativeBettiMotion</code></summary>

[Lean source](../PeriodRelativeBettiMotion.lean) · [Supporting files](../PeriodRelativeBettiMotion/)

`SharpPeriods.RelativeBetti.Motion.labeled` is a parametric isotopy
extension theorem. The parameters belong to a metric space B. Each
time and parameter gives a finite subset of the complex plane. Assume
upper and lower continuity, a uniform finite bound on cardinality
and constant cardinality along *each time interval*. The theorem
constructs a family of homeomorphisms starting at the identity and
carrying all continuous subconfigurations along the motion. The
maps and their inverses depend jointly continuously on all variables.
The cardinality can drop as the transverse parameter varies.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodrelativebettimotion)

</details>

<a name="periodrelativebettistrata"></a>

<details>
<summary>Algebraic tests for parametric isotopy · <code>PeriodRelativeBettiStrata</code></summary>

[Lean source](../PeriodRelativeBettiStrata.lean) · [Supporting files](../PeriodRelativeBettiStrata/)

`SharpPeriods.RelativeBetti.Strata.verified` combines a plane isotopy theorem, simultaneous lifting in complex affine space, the corresponding theorem for arbitrary finite-type affine complex schemes, and generic homotopy equivalence of fiber inclusions over the complex line.

[periodrelativebettimotion](#periodrelativebettimotion) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodrelativebettistrata)

</details>

<a name="periodrelativebettigeometric"></a>

<details>
<summary>Algebraic stratification of relative scheme families · <code>PeriodRelativeBettiGeometric</code></summary>

[Lean source](../PeriodRelativeBettiGeometric.lean) · [Supporting files](../PeriodRelativeBettiGeometric/)

`SharpPeriods.RelativeBetti.Geometric.verified` gives a common finite algebraic stratification of the base of finitely many complex scheme pairs. Each morphism has finite-type complex source and target and a closed immersion specifying its relative part. The proof imposes no properness, separatedness or nonsingularity on the input schemes.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodrelativebettigeometric)

</details>

<a name="periodgeometricstrata"></a>

<details>
<summary>Strata of an algebraic family · <code>PeriodGeometricStrata</code></summary>

[Lean source](../PeriodGeometricStrata.lean) · [Supporting files](../PeriodGeometricStrata/)

[Partition](../PeriodGeometricStrata/Partition.lean) handles finite stratification and [Site](../PeriodGeometricStrata/Site.lean) sets up the smooth loci. [Cycles](../PeriodGeometricStrata/Cycles.lean) and [Transport](../PeriodGeometricStrata/Transport.lean) compare the relative cycles on restrictions of the family. [Periods](../PeriodGeometricStrata/Periods.lean) assembles the resulting period graphs.

</details>

<a name="periodrelativebettidegrees"></a>

<details>
<summary>One finite bound for all degrees · <code>PeriodRelativeBettiDegrees</code></summary>

[Lean source](../PeriodRelativeBettiDegrees.lean) · [Supporting files](../PeriodRelativeBettiDegrees/)

`SharpPeriods.RelativeBetti.Degrees.verified` produces an integer n,
a smooth affine hypercover of height n + 2 and one finite smooth
algebraic stratification for each finite-type complex family with
a closed subscheme. Integral and complex relative singular homology
vanish in degrees at least n on every fiber. The same diagram
computes all the remaining Betti degrees and their transport.
On each stratum, and after every finite-type change of base into
it, the derived direct image of the restricted pair has zero
cohomology sheaves in degrees at least n.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodrelativebettidegrees)

</details>

<a name="periodrelativebettizero"></a>

<details>
<summary>Degree-zero geometric periods · <code>PeriodRelativeBettiZero</code></summary>

[Lean source](../PeriodRelativeBettiZero.lean) · [Supporting files](../PeriodRelativeBettiZero/)

The closed target is `SharpPeriods.RelativeBetti.Zero.verified` in [Theorem.lean](../PeriodRelativeBettiZero/Theorem.lean). For every stable geometric pair of degree zero on a smooth stratum, there are finitely many transport maps along paths between any two fixed points. In particular its monodromy is finite. The pairing on cohomology is the sum of products of component values. It is integral on the Betti lattice, symmetric, positive on a nonzero vector paired with its rational conjugate, and invariant under transport.

[PeriodRelativeBettiZero/Components](../PeriodRelativeBettiZero/Components.lean) · [PeriodRelativeBettiZero/Topology](../PeriodRelativeBettiZero/Topology.lean) · [PeriodRelativeBettiZero/Mapping](../PeriodRelativeBettiZero/Mapping.lean) · [PeriodRelativeBettiZero/Path](../PeriodRelativeBettiZero/Path.lean) · [PeriodRelativeBettiZero/Dot](../PeriodRelativeBettiZero/Dot.lean) · [PeriodRelativeBettiZero/Form](../PeriodRelativeBettiZero/Form.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodrelativebettizero)

</details>

<a name="periodrelativebettimonodromy"></a>

<details>
<summary>Local monodromy of relative Betti groups · <code>PeriodRelativeBettiMonodromy</code></summary>

[Lean source](../PeriodRelativeBettiMonodromy.lean) · [Supporting files](../PeriodRelativeBettiMonodromy/) · `SharpPeriods.RelativeBetti.Monodromy.verified`

For a geometric scheme pair on a smooth base, `geometric P f h γ` proves one `Conclusion` about the action of the loop `γ` mapped into the base by `f`.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodrelativebettimonodromy)

</details>

<a name="periodrelativebettidisc"></a>

<details>
<summary>Local monodromy for relative algebraic families · <code>PeriodRelativeBettiDisc</code></summary>

[Lean source](../PeriodRelativeBettiDisc.lean) · [Supporting files](../PeriodRelativeBettiDisc/)

For a finite list of finite type pairs over a locally finite-type complex base immersed in an ambient scheme of the same kind, take a holomorphic disc germ in the ambient space meeting the base arbitrarily near the puncture. It lifts uniquely on a sufficiently small punctured disc. `RelativeBetti.DiscMonodromy.verified` gives quasi-unipotent monodromy on the original relative fibers in every degree.

[periodrelativebettimonodromy](#periodrelativebettimonodromy) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodrelativebettidisc)

</details>

## Direct images and their perverse layers

The order of restriction and direct image matters. Check the [base change hypotheses](#periodrelativebettibasechange) for the original family. The [regular realization](#periodrelativebettirealization) uses the direct image for the restricted family and the shift by the dimension of the stratum.

<a name="periodderivedimage"></a>

<details>
<summary>Relative derived direct image · <code>PeriodDerivedImage</code></summary>

[Lean source](../PeriodDerivedImage.lean) · [Supporting files](../PeriodDerivedImage/)

[Cone](../PeriodDerivedImage/Cone.lean) and [Relative](../PeriodDerivedImage/Relative.lean) treat the shifted cone of a restriction map between sheaves. For an epimorphism its relative image is computed by resolving the kernel. [Flasque](../PeriodDerivedImage/Flasque.lean) proves acyclicity for the direct image and [Nat](../PeriodDerivedImage/Nat.lean) identifies its cohomology using a nonnegative flasque resolution.

[`DerivedImage.verified`](../PeriodDerivedImage.lean) records these statements. The [relative Betti construction](#periodrelativebettirealization) applies them to algebraic pairs.

</details>

<a name="periodrelativebettiimage"></a>

<details>
<summary>The relative derived direct image · <code>PeriodRelativeBettiImage</code></summary>

[Lean source](../PeriodRelativeBettiImage.lean) · [Supporting files](../PeriodRelativeBettiImage/)

`SharpPeriods.RelativeBetti.Image.verified` proves the bundled statement
`Claims`. The construction uses Mathlib's bounded below derived category of
sheaves of complex vector spaces on the complex points.

[periodderivedimage](#periodderivedimage) · [periodrelativebetti](#periodrelativebetti) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodrelativebettiimage)

</details>

<a name="periodrelativebettiscalar"></a>

<details>
<summary>Rational relative singular cohomology · <code>PeriodRelativeBettiScalar</code></summary>

[Lean source](../PeriodRelativeBettiScalar.lean) · [Supporting files](../PeriodRelativeBettiScalar/)

The main theorem is `SharpPeriods.RelativeBetti.Scalar.verified`.
It concerns the actual homology of the dual relative singular chain complex, with rational, integral and complex coefficients. Evaluation against integral cycles determines the comparison map. For every pair with finitely generated integral homology in degree (k), extension of scalars from rational to complex cohomology in that degree is an isomorphism. The integral lattice spans exactly the rational structure. Finite generation in the preceding degree ensures that the kernel of the map from integral cohomology is its torsion subgroup.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodrelativebettiscalar)

</details>

<a name="periodrelativebettirational"></a>

<details>
<summary>Rational relative derived images · <code>PeriodRelativeBettiRational</code></summary>

[Lean source](../PeriodRelativeBettiRational.lean) · [Supporting files](../PeriodRelativeBettiRational/) · `SharpPeriods.RelativeBetti.Rational.verified`

For a complex scheme of finite type, a closed subscheme and a morphism to a locally finite type complex base, it compares the actual relative direct images over the rationals and complex numbers. There is no properness, separatedness, smoothness or local triviality assumption.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodrelativebettirational)

</details>

<a name="periodrelativebettiexact"></a>

<details>
<summary>The exact sequence of a scheme pair · <code>PeriodRelativeBettiExact</code></summary>

[Lean source](../PeriodRelativeBettiExact.lean) · [Supporting files](../PeriodRelativeBettiExact/)

[`SharpPeriods.RelativeBetti.LongExact.verified`](../PeriodRelativeBettiExact/Theorem.lean) proves exact comparison for a finite-type complex scheme mapped to a locally finite-type base and marked by a closed subscheme. `triple p i` adds the two absolute terms, modeled by empty markings. The schemes may be singular. A morphism of triples is an actual commutative square of scheme pairs over the base.

[PeriodRelativeBettiExact/Sequence](../PeriodRelativeBettiExact/Sequence.lean) · [PeriodRelativeBettiExact/Change](../PeriodRelativeBettiExact/Change.lean) · [PeriodRelativeBettiExact/Integer](../PeriodRelativeBettiExact/Integer.lean) · [PeriodRelativeBettiExact/Derived](../PeriodRelativeBettiExact/Derived.lean) · [PeriodRelativeBettiExact/Unital](../PeriodRelativeBettiExact/Unital.lean) · [PeriodRelativeBettiExact/System](../PeriodRelativeBettiExact/System.lean) · [PeriodRelativeBettiExact/Exact](../PeriodRelativeBettiExact/Exact.lean) · [PeriodRelativeBettiExact/NaturalDR](../PeriodRelativeBettiExact/NaturalDR.lean) · [PeriodRelativeBettiExact/Parallel](../PeriodRelativeBettiExact/Parallel.lean) · [PeriodRelativeBettiExact/Strata](../PeriodRelativeBettiExact/Strata.lean) · [PeriodRelativeBettiExact/Flags](../PeriodRelativeBettiExact/Flags.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodrelativebettiexact)

</details>

<a name="periodrelativebettibasechange"></a>

<details>
<summary>Base change for the relative Betti direct image · <code>PeriodRelativeBettiBaseChange</code></summary>

[Lean source](../PeriodRelativeBettiBaseChange.lean) · [Supporting files](../PeriodRelativeBettiBaseChange/)

Let $p:X\to S$ be a morphism of complex schemes and $i:Y\hookrightarrow X$ a closed immersion. The question is whether the periods on a smooth piece of $S$ describe the restriction of the **original** relative direct image. [Theorem.lean](../PeriodRelativeBettiBaseChange/Theorem.lean) proves `SharpPeriods.RelativeBetti.BaseChange.verified`. Proper maps give an affirmative answer on every piece of a suitable finite stratification. Arbitrary maps give an affirmative answer over a common dense open. A punctured line shows why the distinction matters.

[PeriodRelativeBettiBaseChange/Derived](../PeriodRelativeBettiBaseChange/Derived.lean) · [PeriodRelativeBettiBaseChange/Scalar](../PeriodRelativeBettiBaseChange/Scalar.lean) · [PeriodRelativeBettiBaseChange/Full](../PeriodRelativeBettiBaseChange/Full.lean) · [periodrelativebettirational](#periodrelativebettirational) · [PeriodRelativeBettiBaseChange/Obstruction](../PeriodRelativeBettiBaseChange/Obstruction.lean) · [periodrelativebettilocal](#periodrelativebettilocal) · [PeriodRelativeBettiBaseChange/Proper](../PeriodRelativeBettiBaseChange/Proper.lean) · [PeriodRelativeBettiBaseChange/Relative](../PeriodRelativeBettiBaseChange/Relative.lean) · [PeriodRelativeBettiBaseChange/Close](../PeriodRelativeBettiBaseChange/Close.lean) · [PeriodRelativeBettiBaseChange/Consecutive](../PeriodRelativeBettiBaseChange/Consecutive.lean) · [PeriodRelativeBettiBaseChange/Uniform](../PeriodRelativeBettiBaseChange/Uniform.lean) · [PeriodRelativeBettiBaseChange/Connecting](../PeriodRelativeBettiBaseChange/Connecting.lean) · [periodrelativebettiexact](#periodrelativebettiexact) · [PeriodRelativeBettiBaseChange/Realization](../PeriodRelativeBettiBaseChange/Realization.lean) · [PeriodRelativeBettiBaseChange/Evaluation](../PeriodRelativeBettiBaseChange/Evaluation.lean) · [PeriodRelativeBettiBaseChange/Lattice](../PeriodRelativeBettiBaseChange/Lattice.lean) · [PeriodRelativeBettiBaseChange/Periods](../PeriodRelativeBettiBaseChange/Periods.lean) · [periodrelativebettirealization](#periodrelativebettirealization) · [periodrelativebettiperverse](#periodrelativebettiperverse) · [PeriodRelativeBettiBaseChange/Counterexample](../PeriodRelativeBettiBaseChange/Counterexample.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodrelativebettibasechange)

</details>

<a name="periodrelativebettiperverse"></a>

<details>
<summary>Perverse cohomology on a smooth stratum · <code>PeriodRelativeBettiPerverse</code></summary>

[Lean source](../PeriodRelativeBettiPerverse.lean) · [Supporting files](../PeriodRelativeBettiPerverse/) · `SharpPeriods.RelativeBetti.Perverse.verified`

For every finite-type complex scheme pair over a finite-type complex base, `strata` constructs a finite partition of the entire Zariski space. Every piece is a smooth affine immersion of pure relative dimension over the complex numbers. The partition satisfies the frontier condition. A single finite smooth affine hypercover and a single bound on the nonzero Betti degrees work on all pieces.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodrelativebettiperverse)

</details>

<a name="periodrelativebetticoefficients"></a>

<details>
<summary>Rational coefficients in the geometric comparison · <code>PeriodRelativeBettiCoefficients</code></summary>

[Lean source](../PeriodRelativeBettiCoefficients.lean) · [Supporting files](../PeriodRelativeBettiCoefficients/)

The closed target is `SharpPeriods.RelativeBetti.Coefficients.verified` in [Theorem.lean](../PeriodRelativeBettiCoefficients/Theorem.lean). It checks that the rational structure of the smooth realization is induced by the original rational relative derived direct image.

[PeriodRelativeBettiCoefficients/Natural](../PeriodRelativeBettiCoefficients/Natural.lean) · [PeriodRelativeBettiCoefficients/Derived](../PeriodRelativeBettiCoefficients/Derived.lean) · [PeriodRelativeBettiCoefficients/Scheme](../PeriodRelativeBettiCoefficients/Scheme.lean) · [PeriodRelativeBettiCoefficients/Perverse](../PeriodRelativeBettiCoefficients/Perverse.lean) · [PeriodRelativeBettiCoefficients/Stalk](../PeriodRelativeBettiCoefficients/Stalk.lean) · [PeriodRelativeBettiCoefficients/Integer](../PeriodRelativeBettiCoefficients/Integer.lean) · [PeriodRelativeBettiCoefficients/Fiber](../PeriodRelativeBettiCoefficients/Fiber.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodrelativebetticoefficients)

</details>

<a name="periodrelativebettirealization"></a>

<details>
<summary>Rational Riemann–Hilbert comparison for geometric periods · <code>PeriodRelativeBettiRealization</code></summary>

[Lean source](../PeriodRelativeBettiRealization.lean) · [Supporting files](../PeriodRelativeBettiRealization/)

`SharpPeriods.PerversePeriods.verified` proves existence, uniqueness, transport, stratification and quantitative sharpness. The direct images are taken after restricting the scheme pair to the given base. The total space and its closed subscheme may be singular.

[periodrelativebettiperverse](#periodrelativebettiperverse) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodrelativebettirealization)

</details>

## Computing Betti groups by smooth affine resolutions

[Resolution of a pair](#periodrelativebettiresolve) treats the total space and its marking together. Follow the augmentation from the total chain complex to the original chains, then check [transport along paths](#periodrelativebettitravel) on the diagram.

<a name="periodrelativebettiresolve"></a>

<details>
<summary>Smooth affine resolutions of relative singular homology · <code>PeriodRelativeBettiResolve</code></summary>

[Lean source](../PeriodRelativeBettiResolve.lean) · [Supporting files](../PeriodRelativeBettiResolve/)

`SharpPeriods.Hyperdescent.Pair.verified` applies to any
finite-type complex scheme X and any closed immersion Y → X. At any
prescribed finite height N it constructs two compatible augmented
simplicial resolutions. Every positive term is affine and smooth
over the ground field. The relative diagram computes the relative
singular homology of the pair of complex point spaces in every degree
k with k + 2 ≤ N. Neither reducedness nor separatedness is required.

[periodrelativebettihyper](#periodrelativebettihyper) · [periodrelativebetticone](#periodrelativebetticone) · [periodrelativebettiladder](#periodrelativebettiladder) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodrelativebettiresolve)

</details>

<a name="periodsmoothcover"></a>

<details>
<summary>Smooth affine sources for singular schemes · <code>PeriodSmoothCover</code></summary>

[Lean source](../PeriodSmoothCover.lean) · [Supporting files](../PeriodSmoothCover/)

[Theorem.lean](../PeriodSmoothCover/Theorem.lean) exports `SharpPeriods.SmoothCover.verified`.
For every finite-type complex scheme X, there is a smooth affine scheme
Y with a morphism to X having the following property on complex points.
Every convergent sequence has a subsequence with convergent lifts, and
the limit maps to the prescribed limit. The proof works for nonreduced
and nonseparated targets as well. It does not assert properness or
birationality.

[PeriodSmoothCover/Separated](../PeriodSmoothCover/Separated.lean) · [PeriodSmoothCover/Face](../PeriodSmoothCover/Face.lean) · [PeriodSmoothCover/Factor](../PeriodSmoothCover/Factor.lean) · [PeriodSmoothCover/Charts](../PeriodSmoothCover/Charts.lean) · [PeriodSmoothCover/Affine](../PeriodSmoothCover/Affine.lean) · [PeriodSmoothCover/Source](../PeriodSmoothCover/Source.lean) · [periodhypercover](#periodhypercover) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodsmoothcover)

</details>

<a name="periodhypercover"></a>

<details>
<summary>Smooth affine hypercovers of algebraic pairs · <code>PeriodHypercover</code></summary>

[Lean source](../PeriodHypercover.lean) · [Supporting files](../PeriodHypercover/)

[Theorem.lean](../PeriodHypercover/Theorem.lean) exports `SharpPeriods.Hypercover.verified`.
For every morphism Y → X of finite-type complex schemes and every
finite order N, [Pair.lean](../PeriodHypercover/Pair.lean) gives two compatible augmented
simplicial diagrams. Degree zero is the augmentation. The other degrees
count vertices and are smooth affine schemes. All monotone maps occur,
including degeneracies. Coverage means the subsequence lifting
property in [Lifts.lean](../PeriodHypercover/Lifts.lean) for the matching map at every
positive degree. No claim of a proper or birational resolution is needed.

[PeriodHypercover/Limits](../PeriodHypercover/Limits.lean) · [PeriodHypercover/Matching](../PeriodHypercover/Matching.lean) · [PeriodHypercover/Filling](../PeriodHypercover/Filling.lean) · [periodsmoothcover](#periodsmoothcover) · [PeriodHypercover/Degenerate](../PeriodHypercover/Degenerate.lean) · [PeriodHypercover/Simplicial](../PeriodHypercover/Simplicial.lean) · [PeriodHypercover/Universal](../PeriodHypercover/Universal.lean) · [PeriodHypercover/Base](../PeriodHypercover/Base.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodhypercover)

</details>

<a name="perioddiagramcover"></a>

<details>
<summary>Simultaneous smooth affine hypercovers · <code>PeriodDiagramCover</code></summary>

[Lean source](../PeriodDiagramCover.lean) · [Supporting files](../PeriodDiagramCover/)

`SharpPeriods.DiagramCover.verified` proves that every finite graded diagram of affine algebras of finite type over the complex numbers admits compatible smooth affine hypercovers through any finite order. All two-step cancellations lift, including for diagrams with nontrivial complex arrow weights.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#perioddiagramcover)

</details>

<a name="periodrelativebettiatlas"></a>

<details>
<summary>A smooth affine diagram over one affine base · <code>PeriodRelativeBettiAtlas</code></summary>

[Lean source](../PeriodRelativeBettiAtlas.lean) · [Supporting files](../PeriodRelativeBettiAtlas/)

`SharpPeriods.Hyperdescent.Pair.Atlas.verified` constructs a finite
diagram over Spec K for every morphism from a finite-type complex
scheme to this affine base, every closed marking and every finite
height N. Here K has finite type over ℂ. There is no separatedness
or smoothness condition on the input pair.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodrelativebettiatlas)

</details>

<a name="periodrelativebetticomplex"></a>

<details>
<summary>Total singular chains · <code>PeriodRelativeBettiComplex</code></summary>

[Lean source](../PeriodRelativeBettiComplex.lean) · [Supporting files](../PeriodRelativeBettiComplex/)

Work in `SharpPeriods.Hyperdescent`. This group supplies the homological algebra for [Čech descent](#periodrelativebettinerve). Its vertical chains are finite complex linear combinations of ordinary continuous singular simplices. A horizontal differential is an alternating sum of face maps. A homogeneous total chain in degree `k` can use only the columns through `k`.

[PeriodRelativeBettiComplex/Augment](../PeriodRelativeBettiComplex/Augment.lean) · [PeriodRelativeBettiComplex/Comparison](../PeriodRelativeBettiComplex/Comparison.lean) · [PeriodRelativeBettiComplex/Double](../PeriodRelativeBettiComplex/Double.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodrelativebetticomplex)

</details>

<a name="periodrelativebetticone"></a>

<details>
<summary>Relative singular chains · <code>PeriodRelativeBettiCone</code></summary>

[Lean source](../PeriodRelativeBettiCone.lean) · [Supporting files](../PeriodRelativeBettiCone/)

[Relative.lean](../PeriodRelativeBettiCone/Relative.lean) identifies the homological cone of an embedding with the relative singular chains of the target modulo chains supported on the image, up to quasi-isomorphism. [Square.lean](../PeriodRelativeBettiCone/Square.lean) compares cones under a commutative square. These results use complex coefficients.

[PeriodRelativeBettiCone/Scheme](../PeriodRelativeBettiCone/Scheme.lean) · [periodrelativebettiresolve](#periodrelativebettiresolve) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodrelativebetticone)

</details>

<a name="periodrelativebettisingle"></a>

<details>
<summary>An affine family with empty marking · <code>PeriodRelativeBettiSingle</code></summary>

[Lean source](../PeriodRelativeBettiSingle.lean) · [Supporting files](../PeriodRelativeBettiSingle/)

`SharpPeriods.Hyperdescent.Single.verified` identifies the single-node diagram
of a tower of algebras ℂ → K → R with singular homology over ℂ of the
scheme-theoretic fibers of Spec R → Spec K. The marked subscheme is
defined by the unit ideal. There is no smoothness or finiteness condition
on the tower.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodrelativebettisingle)

</details>

<a name="periodrelativebettiladder"></a>

<details>
<summary>The finite diagram of a relative hypercover · <code>PeriodRelativeBettiLadder</code></summary>

[Lean source](../PeriodRelativeBettiLadder.lean) · [Supporting files](../PeriodRelativeBettiLadder/)

In `SharpPeriods.Hyperdescent.Pair`, `shape N` has two columns of `N` terms. They describe the ambient space and the marked space. The arrows are simplicial faces within each column and the morphism from the marked terms to the ambient terms. The signs and the degree shift on the marked side are those of the homological cone.

[PeriodRelativeBettiLadder/Cancel](../PeriodRelativeBettiLadder/Cancel.lean) · [PeriodRelativeBettiLadder/Sweep](../PeriodRelativeBettiLadder/Sweep.lean) · [PeriodRelativeBettiLadder/Diagram](../PeriodRelativeBettiLadder/Diagram.lean) · [periodrelativebettiresolve](#periodrelativebettiresolve) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodrelativebettiladder)

</details>

<a name="periodrelativebettinerve"></a>

<details>
<summary>Singular Čech descent · <code>PeriodRelativeBettiNerve</code></summary>

[Lean source](../PeriodRelativeBettiNerve.lean) · [Supporting files](../PeriodRelativeBettiNerve/)

The Čech nerve of a relation consists of tuples in one fiber. This group proves exactness of its augmented complex of ordinary complex singular chains under local geometric conditions. The main comparison uses a compact refinement and relative neighborhood deformations in the mixed fiber products. A continuous section of the original cover is unnecessary.

[PeriodRelativeBettiNerve/Subdivision](../PeriodRelativeBettiNerve/Subdivision.lean) · [PeriodRelativeBettiNerve/Total](../PeriodRelativeBettiNerve/Total.lean) · [PeriodRelativeBettiNerve/Fiber](../PeriodRelativeBettiNerve/Fiber.lean) · [PeriodRelativeBettiNerve/Mixed](../PeriodRelativeBettiNerve/Mixed.lean) · [PeriodRelativeBettiNerve/Tame](../PeriodRelativeBettiNerve/Tame.lean) · [periodrelativebettisubmersion](#periodrelativebettisubmersion) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodrelativebettinerve)

</details>

<a name="periodrelativebettisubmersion"></a>

<details>
<summary>Čech descent for morphisms with convergent lifts · <code>PeriodRelativeBettiSubmersion</code></summary>

[Lean source](../PeriodRelativeBettiSubmersion.lean) · [Supporting files](../PeriodRelativeBettiSubmersion/)

The closed target is `SharpPeriods.Hyperdescent.Submersion.verified` in [Morphism.lean](../PeriodRelativeBettiSubmersion/Morphism.lean). For a morphism of finite-type complex schemes, assume every convergent sequence in the target has a subsequence with convergent lifts in the source, including a lift of the specified limit. Then the augmentation of the Čech nerve on complex points induces an isomorphism on complex singular homology in every degree.

[PeriodRelativeBettiSubmersion/Bounds](../PeriodRelativeBettiSubmersion/Bounds.lean) · [PeriodRelativeBettiSubmersion/Graph](../PeriodRelativeBettiSubmersion/Graph.lean) · [periodrelativebettinerve](#periodrelativebettinerve) · [periodrelativebettihyper](#periodrelativebettihyper) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodrelativebettisubmersion)

</details>

<a name="periodrelativebettihyper"></a>

<details>
<summary>Singular cohomological descent · <code>PeriodRelativeBettiHyper</code></summary>

[Lean source](../PeriodRelativeBettiHyper.lean) · [Supporting files](../PeriodRelativeBettiHyper/)

The entries are `SharpPeriods.Hyperdescent.Submersion.verified` and
`SharpPeriods.Hyperdescent.Coskeleton.verified`. Each has the closed
type `Claims` in its respective namespace.

The first theorem treats any morphism of finite-type complex schemes
for which every converging sequence of complex points in the target
has a subsequence lifting to a converging sequence above the same
limit. The augmentation from the total singular chains of its Čech
nerve induces an isomorphism on complex singular homology.

[periodrelativebetticone](#periodrelativebetticone) · [periodrelativebetticomplex](#periodrelativebetticomplex) · [periodrelativebettinerve](#periodrelativebettinerve) · [periodrelativebettisubmersion](#periodrelativebettisubmersion) · [periodhypercover](#periodhypercover) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodrelativebettihyper)

</details>

<a name="periodrelativebettistack"></a>

<details>
<summary>Betti descent for a finite algebraic diagram · <code>PeriodRelativeBettiStack</code></summary>

[Lean source](../PeriodRelativeBettiStack.lean) · [Supporting files](../PeriodRelativeBettiStack/)

`SharpPeriods.Hyperdescent.Stack.verified` applies to every weighted diagram of affine algebras of finite type over ℂ, over a common finite-type base algebra. Its formal weighted composites cancel in the sense of `AlgebraicBundleDiagram.Rings`. The input algebras can be singular. The theorem constructs a finite diagram of absolutely smooth affine algebras. For truncation height `N`, one diagram serves every degree `k` with `k+2 ≤ N`.

[periodrelativebettihyper](#periodrelativebettihyper) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodrelativebettistack)

</details>

<a name="periodrelativebettitravel"></a>

<details>
<summary>Transport on a smooth affine hypercover · <code>PeriodRelativeBettiTravel</code></summary>

[Lean source](../PeriodRelativeBettiTravel.lean) · [Supporting files](../PeriodRelativeBettiTravel/)

`SharpPeriods.Hyperdescent.Pair.Travel.verified` constructs one
smooth affine hypercover of a finite-type complex closed scheme pair
and a finite smooth algebraic partition of the base. The partition
works simultaneously in all degrees k with k + 2 ≤ N, where N is
the number of positive terms in each of the two hypercovers.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodrelativebettitravel)

</details>

<a name="perioddiagramstack"></a>

<details>
<summary>Relative class and period on a simultaneous hypercover · <code>PeriodDiagramStack</code></summary>

[Lean source](../PeriodDiagramStack.lean) · [Supporting files](../PeriodDiagramStack/)

`SharpPeriods.DiagramStack.verified` compares the period of any relative algebraic class in a finite diagram with that of its pullback to a diagram of smooth affine schemes. The absolute coordinate algebras are of finite type over the complex numbers. The initial diagram can have singular terms.

[periodrelativebettistack](#periodrelativebettistack) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#perioddiagramstack)

</details>

## Local analytic comparison

Identify the map from differential forms to singular cochains before comparing it with the sheaf construction. [Agreement of the two maps](#periodanalyticcomparison) is needed to recover the actual value of an integral from the isomorphism.

<a name="periodpoincare"></a>

<details>
<summary>Analytic Poincaré lemma · <code>PeriodPoincare</code></summary>

[Lean source](../PeriodPoincare.lean) · [Supporting files](../PeriodPoincare/)

[Cartan](../PeriodPoincare/Cartan.lean) and [Euler](../PeriodPoincare/Euler.lean) give the radial homotopy computation. [Primitive](../PeriodPoincare/Primitive.lean) constructs an analytic local primitive for a closed positive-degree form with values in a complex Banach space. The closed statement is included in [`AnalyticDR.verified`](../PeriodAnalyticDR.lean).

</details>

<a name="periodcochains"></a>

<details>
<summary>Semialgebraic singular cochains on open subspaces · <code>PeriodCochains</code></summary>

[Lean source](../PeriodCochains.lean) · [Supporting files](../PeriodCochains/)

`Cochains.active f U` retains the singular simplices contained in `U` whose images under the coordinate map `f` have semialgebraic parametrizations. The cochain complex takes a product over all nonnegative dimensions, with the ordinary signed face coboundary on complex coefficients.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodcochains)

</details>

<a name="periodanalyticdr"></a>

<details>
<summary>Analytic de Rham comparison · <code>PeriodAnalyticDR</code></summary>

[Lean source](../PeriodAnalyticDR.lean) · [Supporting files](../PeriodAnalyticDR/)

[Complex](../PeriodAnalyticDR/Complex.lean) constructs the analytic de Rham complex of a smooth algebraic flat bundle. The forms are alternating differential forms in local coordinates. [Primitive](../PeriodAnalyticDR/Primitive.lean) gives local exactness in positive degree and [Zero](../PeriodAnalyticDR/Zero.lean) identifies the degree-zero kernel.

[Resolution](../PeriodAnalyticDR/Resolution.lean) compares the shifted complex with the shifted local system, recovers the comparison on stalks and describes the algebraic sections. The closed statement is [`AnalyticDR.verified`](../PeriodAnalyticDR.lean).

</details>

<a name="periodanalyticcomparison"></a>

<details>
<summary>Agreement of the analytic de Rham comparison maps · <code>PeriodAnalyticComparison</code></summary>

[Lean source](../PeriodAnalyticComparison.lean) · [Supporting files](../PeriodAnalyticComparison/)

`SharpPeriods.AnalyticComparison.verified` compares realizations on the same smooth stratum, with the same specified relative Betti system. An algebraic comparison induces an isomorphism of the full analytic de Rham cochain complexes. The comparison squares commute for the horizontal sheaves, the derived realizations, and the complexification of the rational relative cohomology sheaf. The statement for different shifts first puts the two maps in the same degree.

[PeriodAnalyticComparison/Forms](../PeriodAnalyticComparison/Forms.lean) · [PeriodAnalyticComparison/Complex](../PeriodAnalyticComparison/Complex.lean) · [PeriodAnalyticComparison/Isomorphism](../PeriodAnalyticComparison/Isomorphism.lean) · [PeriodAnalyticComparison/Homology](../PeriodAnalyticComparison/Homology.lean) · [PeriodAnalyticComparison/Faithful](../PeriodAnalyticComparison/Faithful.lean) · [PeriodAnalyticComparison/Derived](../PeriodAnalyticComparison/Derived.lean) · [PeriodAnalyticComparison/Rational](../PeriodAnalyticComparison/Rational.lean) · [PeriodAnalyticComparison/Recovery](../PeriodAnalyticComparison/Recovery.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodanalyticcomparison)

</details>

<a name="periodlogcomparison"></a>

<details>
<summary>Logarithmic comparison on a complementary open · <code>PeriodLogComparison</code></summary>

[Lean source](../PeriodLogComparison.lean) · [Supporting files](../PeriodLogComparison/)

Import `PeriodLogComparison` for `SharpPeriods.LogComparison.verified`
and its bundled statement `Claims`.

Start with a finite `Spread.Family` of smooth charts. The marked
parameters give the local normal crossings divisor. Pullbacks
preserve the boundary in the monomial sense. The only additional
local assumption `Regular` says the marked parameters are
non-zero-divisors. It follows from the two-way boundary
compatibility of a projective atlas, including each component
of a finite projective diagram.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodlogcomparison)

</details>

<a name="periodsmoothbase"></a>

<details>
<summary>Variation on actual complex scheme fibers · <code>PeriodSmoothBase</code></summary>

[Lean source](../PeriodSmoothBase.lean) · [Supporting files](../PeriodSmoothBase/) · `SharpPeriods.Variation.Concrete`

For a separated family of finite type over a finite-type
affine complex base, with a relatively closed subscheme,
take any affine intersection diagram and layout as in
[`PeriodSchemePeriods`](periods.md#periodschemeperiods). No smoothness of the total
space or of the relative subscheme is required.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodsmoothbase)

</details>

## Integration on a smooth affine scheme

[Smooth affine de Rham comparison](#periodalgebraicbundlecompare) is the goal. The local arguments include integration on coordinate sheets and comparison across a coordinate fiber by the [Thom isomorphism](#periodalgebraicbundlethom).

<a name="periodalgebraicbundlecompare"></a>

<details>
<summary>Smooth affine algebraic de Rham comparison · <code>PeriodAlgebraicBundleCompare</code></summary>

[Lean source](../PeriodAlgebraicBundleCompare.lean) · [Supporting files](../PeriodAlgebraicBundleCompare/)

The closed theorem `SharpPeriods.AlgebraicBundleCompare.verified` gives a natural complex-linear isomorphism from the cohomology of the Kähler differential complex to ordinary complex singular cohomology for every smooth complex algebra in Mathlib's sense. The comparison map restricts in any finite presentation to integration of algebraic forms on semialgebraic singular simplices. It commutes with pullback along every algebra homomorphism. Smoothness includes finite presentation. The spaces of complex points carry the topology of pointwise evaluation. In the complexes, the cochains of all nonnegative degrees are grouped into a product with a square-zero differential. Integration and restriction preserve degree.

[periodalgebraicbundleslice](#periodalgebraicbundleslice) · [periodalgebraicbundlethom](#periodalgebraicbundlethom) · [periodsmoothdescent](#periodsmoothdescent) · [periodcochains](#periodcochains) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodalgebraicbundlecompare)

</details>

<a name="periodalgebraicbundleforms"></a>

<details>
<summary>Algebraic de Rham finiteness · <code>PeriodAlgebraicBundleForms</code></summary>

[Lean source](../PeriodAlgebraicBundleForms.lean) · [Supporting files](../PeriodAlgebraicBundleForms/) · `SharpPeriods.AlgebraicBundleForms.verified`

The ground field is arbitrary of
characteristic zero.

`Alternating` splits an alternating array on a finite set of directions
into the arrays with and without one distinguished direction.

[periodalgebraicbundlegrowth](#periodalgebraicbundlegrowth) · [periodalgebraicbundlepush](#periodalgebraicbundlepush) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodalgebraicbundleforms)

</details>

<a name="periodsmoothdescent"></a>

<details>
<summary>Smooth affine comparison from coordinate sheets · <code>PeriodSmoothDescent</code></summary>

[Lean source](../PeriodSmoothDescent.lean) · [Supporting files](../PeriodSmoothDescent/)

`SharpPeriods.SmoothDescent.verified` reduces complex smooth affine comparison to a natural comparison on individual coordinate sheets. Its first conclusion produces a finite principal cover of every smooth affine algebra over a field. Each cover generator, and every multiple of it, gives a localization admitting a sheet.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodsmoothdescent)

</details>

<a name="periodalgebraicbundlesheet"></a>

<details>
<summary>Complex points and analytic scalar functions · <code>PeriodAlgebraicBundleSheet</code></summary>

[Lean source](../PeriodAlgebraicBundleSheet.lean) · [Supporting files](../PeriodAlgebraicBundleSheet/)

The closed statement is `SharpPeriods.AlgebraicBundleSheet.Claims`, proved by `verified`.

The coordinate functions of a sheet give a local homeomorphism from the complex points with their usual topology to complex coordinate space. `inverse` proves existence of a local inverse along which every algebra element evaluates analytically. Its proof inverts the full square polynomial Jacobian, sets the equation coordinates equal to zero, and uses the solution property to recover ring homomorphisms.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodalgebraicbundlesheet)

</details>

<a name="periodalgebraicbundleresidue"></a>

<details>
<summary>Jacobian residues and ordinary affine coframes · <code>PeriodAlgebraicBundleResidue</code></summary>

[Lean source](../PeriodAlgebraicBundleResidue.lean) · [Supporting files](../PeriodAlgebraicBundleResidue/)

`SharpPeriods.AlgebraicBundleResidue.verified` proves
`SharpPeriods.AlgebraicBundleResidue.Claims`.

* `Jacobi.parts` proves the change-of-variables divergence identity for
  two exact differential coframes. The proof differentiates the determinant
  column by column and applies the chain rule to the inverse Jacobian.
* `Ordering` constructs a linear map from the graph module generated by
  normal derivatives to algebraic densities.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodalgebraicbundleresidue)

</details>

<a name="periodalgebraicbundlestokes"></a>

<details>
<summary>Integration on smooth affine sheets · <code>PeriodAlgebraicBundleStokes</code></summary>

[Lean source](../PeriodAlgebraicBundleStokes.lean) · [Supporting files](../PeriodAlgebraicBundleStokes/)

The closed statement is `SharpPeriods.AlgebraicBundleStokes.Claims`, proved by `verified`.

`integrate` maps the algebraic exterior complex of a sheet to tame singular cochains of its complex points in any finite polynomial embedding. The map is defined on every subset. `Analytic.integrate` integrates forms with locally holomorphic coefficients on open subsets, and `analytic_eq` compares the two constructions.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodalgebraicbundlestokes)

</details>

<a name="perioddiscrete"></a>

<details>
<summary>Comparison in dimension zero · <code>PeriodDiscrete</code></summary>

[Lean source](../PeriodDiscrete.lean) · [Supporting files](../PeriodDiscrete/)

`Discrete.evaluation` identifies the coordinate ring of an affine sheet with empty differential frame with all complex-valued functions on its finite set of points. The Kähler differential module vanishes, so the algebra is étale over the algebraically closed ground field.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#perioddiscrete)

</details>

<a name="periodtube"></a>

<details>
<summary>Tubes over complex local coordinates · <code>PeriodTube</code></summary>

[Lean source](../PeriodTube.lean) · [Supporting files](../PeriodTube/)

`Tube.construct` gives an open tube over the zero fiber of the first coordinate of any local homeomorphism from a metric space to a product of the complex line with a topological space. Each normal disc has a positive radius depending continuously on the point of the fiber. The tube map preserves the remaining coordinates.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodtube)

</details>

<a name="periodtubedivision"></a>

<details>
<summary>Dividing a holomorphic difference by a normal coordinate · <code>PeriodTubeDivision</code></summary>

[Lean source](../PeriodTubeDivision.lean) · [Supporting files](../PeriodTubeDivision/)

`TubeDivision.analytic` proves analyticity of the difference quotient of a holomorphic germ on a complex line times an arbitrary complex normed space, with its first partial derivative used on the zero fiber. `TubeDivision.lift` gives the local product identity.

In `Power` the multilinear coefficients telescope after replacing the first coordinate by zero one argument at a time. The divided series still has positive radius. `Theorem` sums this identity and differentiates on the zero fiber. The closed statement is `TubeDivision.verified`.

</details>

<a name="periodtubular"></a>

<details>
<summary>The Thom isomorphism of a complex normal coordinate · <code>PeriodTubular</code></summary>

[Lean source](../PeriodTubular.lean) · [Supporting files](../PeriodTubular/)

`Tubular.Context` supplies a tube over the zero fiber of a continuous coordinate, together with semialgebraic descriptions of the ambient space and that fiber. `Tubular.verified` constructs such a tube for local homeomorphisms from a metric space. The relative complex is the cone of restriction to the complement.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodtubular)

</details>

<a name="periodalgebraicbundlelog"></a>

<details>
<summary>Residues in the cohomology of affine sheets · <code>PeriodAlgebraicBundleLog</code></summary>

[Lean source](../PeriodAlgebraicBundleLog.lean) · [Supporting files](../PeriodAlgebraicBundleLog/)

`SharpPeriods.AlgebraicBundleLog.verified` proves the closed statement `Claims`. The result uses all exterior degrees together.

A `Puncture X Y a` is a change of sheet realizing localization at the first coordinate minus the scalar a. `openAt` is the canonical example. A relative cocycle in the cone of restriction consists of a closed form on X and a primitive of its restriction to Y. In coordinates a logarithmic primitive has vanishing first component and second component c divided by the translated coordinate. Its residue is c restricted to the fiber.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodalgebraicbundlelog)

</details>

<a name="periodalgebraicbundlethom"></a>

<details>
<summary>Integration across a coordinate fiber · <code>PeriodAlgebraicBundleThom</code></summary>

[Lean source](../PeriodAlgebraicBundleThom.lean) · [Supporting files](../PeriodAlgebraicBundleThom/) · `SharpPeriods.AlgebraicBundleThom.verified`

For an arbitrary regular coordinate fiber of a smooth affine sheet, the relative integration map identifies the algebraic logarithmic residue with the topological Thom isomorphism up to the scalar −2πi. The sign here comes from subtracting the upper and lower jumps of the chosen logarithms. Consequently comparison on the fiber and its complement implies comparison on the sheet.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodalgebraicbundlethom)

</details>

<a name="periodalgebraicbundleslice"></a>

<details>
<summary>Comparison away from finitely many fibers · <code>PeriodAlgebraicBundleSlice</code></summary>

[Lean source](../PeriodAlgebraicBundleSlice.lean) · [Supporting files](../PeriodAlgebraicBundleSlice/)

The checked entry point `SharpPeriods.AlgebraicBundleSlice.verified` proves `Claims`. Write a smooth affine sheet as a family over the complex line using one of its coordinates. After inverting a nonzero polynomial in that coordinate, the inclusion of each fiber over any contractible open part of the punctured line induces an isomorphism on cohomology. If integration computes the cohomology of the individual fibers, then it computes the absolute cohomology of this localized sheet.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodalgebraicbundleslice)

</details>

## Completed forms and independence of coordinates

[Completion](#periodderham) allows a closed scheme to be presented inside a smooth ambient space. For a pair, check how the complex and its pairing behave under a change of embedding, a [refinement of the cover](#periodrefinement) and a change of base.

<a name="periodderham"></a>

<details>
<summary>Algebraic differential forms and their completions · <code>PeriodDeRham</code></summary>

[Lean source](../PeriodDeRham.lean) · [Supporting files](../PeriodDeRham/) · `SharpPeriods.DeRham`

The algebraic results hold over arbitrary
commutative rings.

`exterior K A n` identifies `Omega K A n` with the nth exterior
power of Mathlib's Kähler differentials of A over K.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodderham)

</details>

<a name="periodformalpair"></a>

<details>
<summary>Relative Gauss–Manin cohomology · <code>PeriodFormalPair</code></summary>

[Lean source](../PeriodFormalPair.lean) · [Supporting files](../PeriodFormalPair/)

For finite algebraic covers with compatible ideals over a field containing $\mathbb C$, `SharpPeriods.FormalPair.verified` gives the long exact sequence of the completed pair and compatibility with the connection. The chart rings may be singular.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodformalpair)

</details>

<a name="periodformalsmooth"></a>

<details>
<summary>Comparison of smooth embeddings · <code>PeriodFormalSmooth</code></summary>

[Lean source](../PeriodFormalSmooth.lean) · [Supporting files](../PeriodFormalSmooth/)

For a surjection from a polynomial algebra onto a formally smooth algebra over a complex base algebra, complete the relative forms at an ideal and its inverse image. By `SharpPeriods.FormalSmooth.poincare`, restriction is surjective in each degree with acyclic kernel.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodformalsmooth)

</details>

<a name="periodhomotopy"></a>

<details>
<summary>Independence of polynomial embeddings · <code>PeriodHomotopy</code></summary>

[Lean source](../PeriodHomotopy.lean) · [Supporting files](../PeriodHomotopy/)

The principal results are in
`SharpPeriods.Homotopy` and `SharpPeriods.Embeddings.Generators`.

* `Motion.homotopy` gives the homotopy identity on the adic
  completions for moving algebra homomorphisms preserving the
  ideals. `Square.completion` proves its naturality.
* `Flow.homotopy` gives the identity on the total Čech complex.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodhomotopy)

</details>

<a name="periodthickening"></a>

<details>
<summary>Nilpotent thickenings and periods · <code>PeriodThickening</code></summary>

[Lean source](../PeriodThickening.lean) · [Supporting files](../PeriodThickening/)

The statements are in `SharpPeriods.Thickening`. On a finite
diagram of finite-type algebras over a Noetherian complex algebra,
`reduction A k` is a canonical linear isomorphism in every
cohomological degree. Its target uses the coordinate rings modulo
the radicals of the defining ideals. `horizontal` intertwines
the two formal Gauss–Manin actions. Two morphisms into a diagram
which agree modulo the radicals of its ideals induce the same
map on these classes.

[PeriodThickening/Cofinal](../PeriodThickening/Cofinal.lean) · [PeriodThickening/Comparison](../PeriodThickening/Comparison.lean) · [PeriodThickening/Reduction](../PeriodThickening/Reduction.lean) · [PeriodThickening/Origin](../PeriodThickening/Origin.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodthickening)

</details>

<a name="periodformalunion"></a>

<details>
<summary>Mayer–Vietoris for closed algebraic pairs · <code>PeriodFormalUnion</code></summary>

[Lean source](../PeriodFormalUnion.lean) · [Supporting files](../PeriodFormalUnion/)

Import `PeriodFormalUnion` for `SharpPeriods.FormalUnion.verified`.
The binary geometric-origin result `Support.origin` is also available
from `PeriodFormalUnion.Theorem`.

A `Support A` specifies an ideal in each ring of the underlying
affine covering, compatible with restriction. The diagrams may be
singular. The union uses the intersection of the two ideals, and
the intersection uses their sum. The rings are of finite type over
a field containing the complex numbers.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodformalunion)

</details>

<a name="periodalgebraicbundleadic"></a>

<details>
<summary>Relative completion along closed unions · <code>PeriodAlgebraicBundleAdic</code></summary>

[Lean source](../PeriodAlgebraicBundleAdic.lean) · [Supporting files](../PeriodAlgebraicBundleAdic/)

`SharpPeriods.AlgebraicBundleAdic.verified` proves generic finiteness of completed relative de Rham cohomology in a finite polynomial ambient space, compatibility with principal localization, and stability of the closed support condition under arbitrary base change.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodalgebraicbundleadic)

</details>

<a name="periodlocalization"></a>

<details>
<summary>Localization of completed relative differential forms · <code>PeriodLocalization</code></summary>

[Lean source](../PeriodLocalization.lean) · [Supporting files](../PeriodLocalization/) · `SharpPeriods.Localization`

* `etale` proves base change of every exterior degree along a
  flat formally étale algebra map. `localized` applies this
  result to any multiplicative set.
* `extended_order` identifies the filtrations of a module by
  powers of an ideal and by powers of its extension.
* `verified` identifies the completion of localized forms with
  the completed forms of the localized algebra. Its formula on
  finite representatives specifies the identification uniquely.
* `Sections.transfers` and `Sections.restrict` prove naturality
  for compatible restriction maps. The latter uses the explicit
  maps on principal opens from [`PeriodKoszul`](#periodkoszul).

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodlocalization)

</details>

<a name="periodalgebraicbundlecuts"></a>

<details>
<summary>Principal restriction of completed forms · <code>PeriodAlgebraicBundleCuts</code></summary>

[Lean source](../PeriodAlgebraicBundleCuts.lean)

`SharpPeriods.AlgebraicBundleCuts.verified` proves a short exact sequence on each degree of formal relative Kähler forms. It applies to a smooth Noetherian ambient algebra and an arbitrary ideal, for a principal cut by a non-zero-divisor of the base. The quotient carries the extended ideal.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodalgebraicbundlecuts)

</details>

<a name="periodkoszul"></a>

<details>
<summary>Affine gluing for completed modules · <code>PeriodKoszul</code></summary>

[Lean source](../PeriodKoszul.lean) · [Supporting files](../PeriodKoszul/)

Let $R$ be a commutative ring, $I$ an ideal, $M$ an $R$-module,
and $p_i$ a finite ordered family of elements of $R$. If the
principal opens cover the closed set $V(I)$, then
`SharpPeriods.Koszul.completed_affine` proves exactness of the
augmented Čech complex whose entry at $S$ is the $I$-adic completion of

$$M\left[1/\prod_{i\in S}p_i\right].$$

The empty set is the augmentation. The differential is the alternating
sum of completed restrictions to smaller opens. The theorem requires
neither finite generation of $M$ nor Noetherianity of $R$.

[PeriodKoszul/Clearing](../PeriodKoszul/Clearing.lean) · [PeriodKoszul/Vanishing](../PeriodKoszul/Vanishing.lean) · [PeriodKoszul/Quotient](../PeriodKoszul/Quotient.lean) · [PeriodKoszul/Layers](../PeriodKoszul/Layers.lean) · [PeriodKoszul/Tower](../PeriodKoszul/Tower.lean) · [PeriodKoszul/Exact](../PeriodKoszul/Exact.lean) · [PeriodKoszul/Index](../PeriodKoszul/Index.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodkoszul)

</details>

<a name="periodaffinedescent"></a>

<details>
<summary>Affine descent for formal relative de Rham cohomology · <code>PeriodAffineDescent</code></summary>

[Lean source](../PeriodAffineDescent.lean) · [Supporting files](../PeriodAffineDescent/)

If `LocalCover` holds on all intersections indexed only by the omitted charts, including relative intersections, restriction to the retained charts induces an isomorphism on formal relative de Rham cohomology. The test uses finite principal covers and checks the ideals after localization.

[periodlocalization](#periodlocalization) · [periodsubcover](#periodsubcover) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodaffinedescent)

</details>

<a name="periodleray"></a>

<details>
<summary>Descent for completed affine diagrams · <code>PeriodLeray</code></summary>

[Lean source](../PeriodLeray.lean) · [Supporting files](../PeriodLeray/) · `SharpPeriods.Leray`

An injective map of chart indices selects a subcover and may
reorder its charts. The supported subcomplex consists of cochains
that vanish when every chart index is selected. A corner is a
fixed set of omitted vertices together with all subsets of the
selected vertices. The relative vertex counts as omitted, so the
same argument treats the boundary of the pair.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodleray)

</details>

<a name="periodrefinement"></a>

<details>
<summary>Refinement and the completed de Rham pairing · <code>PeriodRefinement</code></summary>

[Lean source](../PeriodRefinement.lean) · [Supporting files](../PeriodRefinement/) · `SharpPeriods.Refinement`

`total_D` proves that the signed change of indices commutes
with the differential. The function assigning a coarse chart to
each fine chart need not be injective or preserve the order.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodrefinement)

</details>

<a name="periodcoverindependence"></a>

<details>
<summary>Independence of the affine cover of a scheme pair · <code>PeriodCoverIndependence</code></summary>

[Lean source](../PeriodCoverIndependence.lean) · [Supporting files](../PeriodCoverIndependence/) · `SharpPeriods.CoverIndependence`

Take a complex scheme locally of finite type with affine diagonal,
a closed immersion into it and a map to an affine complex base.
Separated families of finite type over affine bases of finite
type satisfy the scheme hypotheses. Supply two finite affine
covers and their intersection rings, as constructed in
[`PeriodSchemes`](periods.md#periodschemes).

[periodaffinedescent](#periodaffinedescent) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodcoverindependence)

</details>

<a name="periodsubcover"></a>

<details>
<summary>Intrinsic cohomology of a principal subcover · <code>PeriodSubcover</code></summary>

[Lean source](../PeriodSubcover.lean) · [Supporting files](../PeriodSubcover/) · `SharpPeriods.Subcover`

`principal` proves that an injective choice of charts induces an
isomorphism on embedding-independent classes, provided the
retained charts give a principal cover on each omitted
intersection. The coefficient algebras have finite type over
a complex base algebra.

[periodleray](#periodleray) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodsubcover)

</details>

<a name="periodbasechange"></a>

<details>
<summary>Formal de Rham classes under change of base · <code>PeriodBaseChange</code></summary>

[Lean source](../PeriodBaseChange.lean) · [Supporting files](../PeriodBaseChange/)

`SharpPeriods.RelativeBase.verified` packages the semilinear
action and its compatibility with relative singular integration.

A `Lift` is a commutative square of ring maps. On algebraic
forms, `Lift.pull` sends the coefficient and all the entries of
each differential word through the upper map. The image of
every old constant is a new constant. The map commutes with
the exterior derivative. If the upper map preserves the
indicated ideals, it preserves their powers, so `Lift.forward`
acts on the full adic completions.

[periodhomotopy](#periodhomotopy) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodbasechange)

</details>

<a name="periodrestriction"></a>

<details>
<summary>The Zariski module of relative algebraic classes · <code>PeriodRestriction</code></summary>

[Lean source](../PeriodRestriction.lean) · [Supporting files](../PeriodRestriction/)

For a separated finite-type family of complex schemes with
a closed marking, `SharpPeriods.LocalPeriods.LocalClass.modules`
is a Mathlib sheaf of modules over the base's actual
structure sheaf. Its underlying sheaf of sets is precisely
`LocalClass.sheaf` in [`PeriodLocalPeriods`](periods.md#periodlocalperiods).
The base can be nonaffine and nonseparated. It is
locally of finite type. All statements allow arbitrary
closed subschemes, including singular and nonreduced ones.
`LocalClass.module_verified` gathers the language
equivalences, functoriality, germ criterion, specialization
law and simultaneous estimates.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodrestriction)

</details>

## Constructing the Gauss–Manin connection

A lift of a relative cocycle to absolute forms gives a [connecting map](#periodconnecting). Follow the action through completion and gluing to the sheaf. [Local freeness](#periodalgebraicbundlefree) here uses coherence as well as the connection.

<a name="periodcoframe"></a>

<details>
<summary>The algebraic Gauss–Manin connecting map · <code>PeriodCoframe</code></summary>

[Lean source](../PeriodCoframe.lean) · [Supporting files](../PeriodCoframe/) · `SharpPeriods.Coframe`

The bundled statement is `verified : Claims`.

**Affine forms**

`relative` constructs differential coordinates from an ordinary
smooth presentation. `finite` gives coordinates over the complex
numbers for a finite extension of a rational function field.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodcoframe)

</details>

<a name="periodconnecting"></a>

<details>
<summary>Computing the intrinsic connection on absolute forms · <code>PeriodConnecting</code></summary>

[Lean source](../PeriodConnecting.lean) · [Supporting files](../PeriodConnecting/)

The statements are in
`SharpPeriods.FormalConnection` and the combined theorem
is `SharpPeriods.Connecting.verified`.

* `base_change` proves horizontality for morphisms over
  arbitrary base maps and related vector fields. Classes
  coming from absolute cohomology are horizontal.
* `connecting` and `every_lift` compute the connection
  by lifting the representative to the absolute de Rham
  complex, differentiating there and contracting with
  the base field.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodconnecting)

</details>

<a name="periodformalconnection"></a>

<details>
<summary>The flat connection on formal relative de Rham classes · <code>PeriodFormalConnection</code></summary>

[Lean source](../PeriodFormalConnection.lean) · [Supporting files](../PeriodFormalConnection/) · `SharpPeriods.FormalConnection`

`gauss` constructs a flat connection on the intrinsic
cohomology of any finite diagram of finite-type algebras
over a complex base algebra. Its arguments are complex
derivations of the base.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodformalconnection)

</details>

<a name="periodalgebraicbundlegm"></a>

<details>
<summary>The Gauss–Manin operator from absolute cochains · <code>PeriodAlgebraicBundleGM</code></summary>

[Lean source](../PeriodAlgebraicBundleGM.lean) · [Supporting files](../PeriodAlgebraicBundleGM/)

`SharpPeriods.AlgebraicBundleGM.verified` gives the formula, naturality and principal freeness statements in `Claims`. The input is the projection to relative cochains and insertion of base coordinate differentials. A relative cocycle lifts to an absolute cochain. Its differential is a sum of the coordinate differentials wedged against new absolute cochains. The new relative classes are independent of these choices and are the covariant derivatives.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodalgebraicbundlegm)

</details>

<a name="periodalgebraicbundlewitness"></a>

<details>
<summary>The formal derivative as an absolute de Rham witness · <code>PeriodAlgebraicBundleWitness</code></summary>

[Lean source](../PeriodAlgebraicBundleWitness.lean) · [Supporting files](../PeriodAlgebraicBundleWitness/) · `SharpPeriods.AlgebraicBundleWitness.verified`

Over a smooth base with differential coordinates, any relative
completed Čech class computed on a polynomial presentation of
the intersection rings gives a class of the ordinary Kähler
diagram. Its image and the images of its formal Gauss–Manin
derivatives admit a **single** absolute witness. The exterior
differential of an absolute lift equals the sum of the coordinate
differentials wedged with lifts of those derivatives, with the
Čech column signs.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodalgebraicbundlewitness)

</details>

<a name="periodalgebraicbundlesheaf"></a>

<details>
<summary>The intrinsic module sheaf and its algebraic connection · <code>PeriodAlgebraicBundleSheaf</code></summary>

[Lean source](../PeriodAlgebraicBundleSheaf.lean) · [Supporting files](../PeriodAlgebraicBundleSheaf/)

`SharpPeriods.AlgebraicBundleSheaf.source` is a sheaf of modules on the actual scheme. Its sections on all Zariski opens are canonically linearly isomorphic to the completed relative cohomology sections of `LocalPeriods.LocalClass.modules`. This change of universe makes the sheaf an object of Mathlib's ordinary category of scheme modules. It retains all the original sections, including classes with zero periods.

[PeriodAlgebraicBundleSheaf/Source](../PeriodAlgebraicBundleSheaf/Source.lean) · [PeriodAlgebraicBundleSheaf/Restriction](../PeriodAlgebraicBundleSheaf/Restriction.lean) · [PeriodAlgebraicBundleSheaf/Germs](../PeriodAlgebraicBundleSheaf/Germs.lean) · [PeriodAlgebraicBundleSheaf/Comparison](../PeriodAlgebraicBundleSheaf/Comparison.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodalgebraicbundlesheaf)

</details>

<a name="periodalgebraicbundleaction"></a>

<details>
<summary>Full differential operators on a smooth complex scheme · <code>PeriodAlgebraicBundleAction</code></summary>

[Lean source](../PeriodAlgebraicBundleAction.lean) · [Supporting files](../PeriodAlgebraicBundleAction/) · `SharpPeriods.AlgebraicBundleAction.verified`

On every smooth complex scheme and every sheaf of modules, `equivalence` identifies a flat algebraic connection with a compatible left action of the ring of all finite-order differential operators on each affine open. `underlying` recovers the original connection. `linear_iff`, `iso` and `uniquely` characterize the morphisms and unique matching isomorphisms by their full left actions.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodalgebraicbundleaction)

</details>

<a name="periodalgebraicbundlefree"></a>

<details>
<summary>Coherent modules with algebraic connection · <code>PeriodAlgebraicBundleFree</code></summary>

[Lean source](../PeriodAlgebraicBundleFree.lean) · [Supporting files](../PeriodAlgebraicBundleFree/) · `SharpPeriods.AlgebraicBundleFree.verified`

On a smooth complex scheme, a sheaf of modules of finite presentation with a flat algebraic connection is locally free. The same holds for an action of the sheaf of finite-order differential operators. The criterion uses the original scheme, sheaf and operators throughout.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodalgebraicbundlefree)

</details>

<a name="periodfreeconnection"></a>

<details>
<summary>Realizing a flat module on an affine scheme · <code>PeriodFreeConnection</code></summary>

[Lean source](../PeriodFreeConnection.lean) · [Supporting files](../PeriodFreeConnection/)

[Theorem.lean](../PeriodFreeConnection/Theorem.lean) exports `SharpPeriods.FreeConnection.verified`.
The inputs are algebraic differential coordinates, a finite free
module, and a Leibniz action of algebraic vector fields with zero
curvature.

[PeriodFreeConnection/Flat](../PeriodFreeConnection/Flat.lean) · [PeriodFreeConnection/Restriction](../PeriodFreeConnection/Restriction.lean) · [PeriodFreeConnection/Model](../PeriodFreeConnection/Model.lean) · [PeriodFreeConnection/Dual](../PeriodFreeConnection/Dual.lean) · [PeriodFreeConnection/Compare](../PeriodFreeConnection/Compare.lean) · [PeriodGeometricPeriods/Model](../PeriodGeometricPeriods/Model.lean) · [PeriodFreeConnection/Arithmetic](../PeriodFreeConnection/Arithmetic.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodfreeconnection)

</details>

<a name="periodalgebraicbundle"></a>

<details>
<summary>Periods on a smooth scheme · <code>PeriodAlgebraicBundle</code></summary>

[Lean source](../PeriodAlgebraicBundle.lean) · [Supporting files](../PeriodAlgebraicBundle/) · `SharpPeriods.AlgebraicBundle.verified`

The input is a mathlib scheme smooth over `Spec ℂ` and a locally free sheaf of modules of finite type. A flat algebraic connection acts on the sections of this sheaf. A left action of the ring of differential operators also gives such a connection.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodalgebraicbundle)

</details>

<a name="periodalgebraicbundleinverse"></a>

<details>
<summary>Inverse image of comparable algebraic connections · <code>PeriodAlgebraicBundleInverse</code></summary>

[Lean source](../PeriodAlgebraicBundleInverse.lean) · [Supporting files](../PeriodAlgebraicBundleInverse/)

Given a morphism of smooth complex schemes, identify the horizontal duals of the two integrable connections along the map. If the source passes the curve test with rational exponents and the target is regular singular, `inverse` gives a unique horizontal isomorphism from the pullback realizing those identifications.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodalgebraicbundleinverse)

</details>

<a name="periodalgebraicbundlerestriction"></a>

<details>
<summary>Restriction and comparison of regular sections · <code>PeriodAlgebraicBundleRestriction</code></summary>

[Lean source](../PeriodAlgebraicBundleRestriction.lean) · [Supporting files](../PeriodAlgebraicBundleRestriction/) · `SharpPeriods.AlgebraicBundleRestriction.verified`

Let `f : X ⟶ Y` be any morphism of smooth complex schemes. Let the connection `F` on the vector bundle `M` on `X` satisfy the rational curve test, and let `G` on the vector bundle `N` on `Y` be regular singular. An `ArithmeticPullback.Identifies` gives fiberwise complex linear identifications of the duals carrying horizontal lifts along paths. It has no algebraicity or definability condition.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodalgebraicbundlerestriction)

</details>

## Relative forms on a smooth affine diagram

Start with [the diagram over the base](#periodalgebraicbundlediagram). Distinguish comparison over a dense open from [comparison on the whole chart](#periodalgebraicbundlefaithful), where a regular comparison model is supplied.

<a name="periodgenericsmooth"></a>

<details>
<summary>Shrinking the base to obtain relative smoothness · <code>PeriodGenericSmooth</code></summary>

[Lean source](../PeriodGenericSmooth.lean) · [Supporting files](../PeriodGenericSmooth/)

[Theorem.lean](../PeriodGenericSmooth/Theorem.lean) exports `SharpPeriods.GenericSmooth.verified`.
Let A be a finite-type complex domain and B a complex algebra smooth
over ℂ with a compatible A-algebra structure. There exists a nonzero
element a of A such that B localized at the image of any multiple of a
is smooth over A. There is no dominance hypothesis.

[PeriodGenericSmooth/Cotangent](../PeriodGenericSmooth/Cotangent.lean) · [PeriodGenericSmooth/Local](../PeriodGenericSmooth/Local.lean) · [PeriodGenericSmooth/Generic](../PeriodGenericSmooth/Generic.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodgenericsmooth)

</details>

<a name="periodalgebraicbundlediagram"></a>

<details>
<summary>Smooth affine diagrams · <code>PeriodAlgebraicBundleDiagram</code></summary>

[Lean source](../PeriodAlgebraicBundleDiagram.lean) · [Supporting files](../PeriodAlgebraicBundleDiagram/)

`SharpPeriods.AlgebraicBundleDiagram.verified` proves both assertions of `Claims`. A `Rings K G` diagram consists of algebras over the complex base algebra K, with arrows of the finite shape G. Two-step compositions cancel in the free complex vector space on algebra maps. The topology on the complex points is the ordinary pointwise topology.

[PeriodAlgebraicBundleDiagram/Rings](../PeriodAlgebraicBundleDiagram/Rings.lean) · [PeriodAlgebraicBundleDiagram/Comparison](../PeriodAlgebraicBundleDiagram/Comparison.lean) · [PeriodAlgebraicBundleDiagram/Grade](../PeriodAlgebraicBundleDiagram/Grade.lean) · [PeriodAlgebraicBundleDiagram/Dual](../PeriodAlgebraicBundleDiagram/Dual.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodalgebraicbundlediagram)

</details>

<a name="periodalgebraicbundlerelative"></a>

<details>
<summary>Relative Kähler forms on affine families · <code>PeriodAlgebraicBundleRelative</code></summary>

[Lean source](../PeriodAlgebraicBundleRelative.lean) · [Supporting files](../PeriodAlgebraicBundleRelative/)

`SharpPeriods.AlgebraicBundleRelative.verified` states the kernel of the absolute-to-relative projection, the cotangent criterion for submersivity and the arithmetic and holonomic Weyl properties in an aligned coordinate sheet.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodalgebraicbundlerelative)

</details>

<a name="periodalgebraicbundlebase"></a>

<details>
<summary>Base change and fiber homology · <code>PeriodAlgebraicBundleBase</code></summary>

[Lean source](../PeriodAlgebraicBundleBase.lean) · [Supporting files](../PeriodAlgebraicBundleBase/)

`SharpPeriods.AlgebraicBundleBase.verified` gives the two assertions in `Claims`. Integration of an absolute class commutes with any map of finite affine diagrams over a homomorphism of complex algebras. Taking the diagram of tensor products with a new base preserves the complex singular homology of every fiber.

[PeriodAlgebraicBundleBase/Change](../PeriodAlgebraicBundleBase/Change.lean) · [PeriodAlgebraicBundleBase/Points](../PeriodAlgebraicBundleBase/Points.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodalgebraicbundlebase)

</details>

<a name="periodalgebraicbundledescent"></a>

<details>
<summary>Relative cohomology of smooth affine families · <code>PeriodAlgebraicBundleDescent</code></summary>

[Lean source](../PeriodAlgebraicBundleDescent.lean) · [Supporting files](../PeriodAlgebraicBundleDescent/)

`SharpPeriods.AlgebraicBundleDescent.verified` proves `Claims` for a smooth algebra over a smooth affine complex base with a commuting differential coordinate frame. The Gauss–Manin module on relative de Rham cohomology is holonomic and satisfies the integral Weyl center criterion. Over a domain it has a finite independent generating family after inverting one nonzero base element.

[PeriodAlgebraicBundleDescent/Mayer](../PeriodAlgebraicBundleDescent/Mayer.lean) · [periodsmoothdescent](#periodsmoothdescent) · [PeriodAlgebraicBundleDescent/Binary](../PeriodAlgebraicBundleDescent/Binary.lean) · [periodalgebraicbundlerelative](#periodalgebraicbundlerelative) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodalgebraicbundledescent)

</details>

<a name="periodalgebraicbundleperiod"></a>

<details>
<summary>Relative Kähler cohomology and ordinary singular classes · <code>PeriodAlgebraicBundlePeriod</code></summary>

[Lean source](../PeriodAlgebraicBundlePeriod.lean) · [Supporting files](../PeriodAlgebraicBundlePeriod/) · `SharpPeriods.AlgebraicBundlePeriod`

The closed proposition `Claims`
and its proof `verified` collect the base change, continuity and
comparison results.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodalgebraicbundleperiod)

</details>

<a name="periodalgebraicbundletransport"></a>

<details>
<summary>Analytic variation of the de Rham comparison · <code>PeriodAlgebraicBundleTransport</code></summary>

[Lean source](../PeriodAlgebraicBundleTransport.lean) · [Supporting files](../PeriodAlgebraicBundleTransport/) · `SharpPeriods.AlgebraicBundleTransport.verified`

The diagram Gauss–Manin connection exists on a dense open set and is arithmetic. On any open set where the hypotheses of `solves` hold, integration against a parallel family of ordinary homology classes gives a horizontal functional.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodalgebraicbundletransport)

</details>

<a name="periodalgebraicbundlecurve"></a>

<details>
<summary>The differential equation of an affine family · <code>PeriodAlgebraicBundleCurve</code></summary>

[Lean source](../PeriodAlgebraicBundleCurve.lean) · [Supporting files](../PeriodAlgebraicBundleCurve/)

The closed statement `SharpPeriods.AlgebraicBundleCurve.Claims` is proved by `verified`.

For any smooth affine coordinate sheet over ℂ with a chosen first coordinate and any additional finite set of forbidden values, `exists_family` constructs a nonzero polynomial and a family after inverting its value in the affine algebra. `Arrow.dense`, `Arrow.torsion` and `Arrow.frame` prove localization of actual relative cohomology by clearing denominators in alternating cochains and coboundaries.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodalgebraicbundlecurve)

</details>

<a name="periodalgebraicbundlecut"></a>

<details>
<summary>Specializing a smooth affine family · <code>PeriodAlgebraicBundleCut</code></summary>

[Lean source](../PeriodAlgebraicBundleCut.lean) · [Supporting files](../PeriodAlgebraicBundleCut/)

`SharpPeriods.AlgebraicBundleCut.verified` constructs a free relative cohomology model, in any fixed total degree, over a nonempty principal open of a smooth irreducible coordinate base. It proves that integration of the chosen basis gives bijective coordinates on ordinary complex homology at **every** point of that open.

[PeriodAlgebraicBundleCut/Forms](../PeriodAlgebraicBundleCut/Forms.lean) · [PeriodAlgebraicBundleCut/Slice](../PeriodAlgebraicBundleCut/Slice.lean) · [PeriodAlgebraicBundleCut/Open](../PeriodAlgebraicBundleCut/Open.lean) · [PeriodAlgebraicBundleCut/Fiber](../PeriodAlgebraicBundleCut/Fiber.lean) · [boundary](boundary.md#periodspecializationetale) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodalgebraicbundlecut)

</details>

<a name="periodalgebraicbundlerealization"></a>

<details>
<summary>Gauss–Manin connections over a dense open subset · <code>PeriodAlgebraicBundleRealization</code></summary>

[Lean source](../PeriodAlgebraicBundleRealization.lean) · [Supporting files](../PeriodAlgebraicBundleRealization/)

For a finite weighted diagram of smooth affine complex algebras over a finite type integral complex base, require cancellation of the two-step composites. In each fixed degree, `dense` gives a principal dense open and a basis specializing to fiber cohomology, with comparison by integration.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodalgebraicbundlerealization)

</details>

<a name="periodalgebraicbundlecoherent"></a>

<details>
<summary>Gauss–Manin comparison on a smooth affine chart · <code>PeriodAlgebraicBundleCoherent</code></summary>

[Lean source](../PeriodAlgebraicBundleCoherent.lean) · [Supporting files](../PeriodAlgebraicBundleCoherent/) · `SharpPeriods.AlgebraicBundleCoherent.verified`

The input is a relatively smooth finite diagram of affine algebras
on a smooth coordinate chart. A `Model` includes a regular singular flat
algebraic bundle on a smooth target, a chart of that bundle with a map from
the base, and a comparison of transported diagram cycles with flat
covectors. It requires surjectivity on homology in degree `k+1` from the initial fiber to
the family over each path. No assumption of finite generation of the
relative cohomology on the whole chart is made.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodalgebraicbundlecoherent)

</details>

<a name="periodalgebraicbundlefaithful"></a>

<details>
<summary>The full comparison over a smooth coordinate chart · <code>PeriodAlgebraicBundleFaithful</code></summary>

[Lean source](../PeriodAlgebraicBundleFaithful.lean) · [Supporting files](../PeriodAlgebraicBundleFaithful/) · `SharpPeriods.AlgebraicBundleFaithful.verified`

For a relatively smooth diagram with a regular comparison model
in degree `k`, it gives the unique base-linear isomorphism from
relative Kähler de Rham cohomology to the sections of the model
defined by integration, including its differential equation.
`LocalModels` asks only for the existence of comparison models
in degrees below `k` near each maximal ideal of the base.
They may have different frames and need not be compatible.

[periodalgebraicbundlecoherent](#periodalgebraicbundlecoherent) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodalgebraicbundlefaithful)

</details>

<a name="periodalgebraicbundlesmooth"></a>

<details>
<summary>Whole-chart comparison for a relatively smooth pair · <code>PeriodAlgebraicBundleSmooth</code></summary>

[Lean source](../PeriodAlgebraicBundleSmooth.lean) · [Supporting files](../PeriodAlgebraicBundleSmooth/)

`SharpPeriods.AlgebraicBundleSmooth.verified` proves the closed
proposition `Claims`. A `GeometricPeriods.Pair` carries the family,
closed marking, degree, and homological stability on a smooth base.
The target may be any regular singular de Rham realization of this
pair, including `GeometricGlobal.image`.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodalgebraicbundlesmooth)

</details>

## Finiteness and the arithmetic equations

[Direct image for holonomic modules](#periodalgebraicbundlepush) controls growth under integration. The [finite filtration argument](#periodalgebraicbundlegrid) passes arithmetic and comparison results from the rows to the total complex.

<a name="periodalgebraicbundlegrowth"></a>

<details>
<summary>Holonomic growth and direct image along one coordinate · <code>PeriodAlgebraicBundleGrowth</code></summary>

[Lean source](../PeriodAlgebraicBundleGrowth.lean) · [Supporting files](../PeriodAlgebraicBundleGrowth/) · `SharpPeriods.AlgebraicBundleGrowth.verified`

A Weyl action consists of commuting coordinate multiplications and commuting differentiations with their usual cross commutators. `Weyl.Holonomic` uses the growth definition for n pairs of operators. There must be an exhaustive filtration by finite-dimensional spaces, with dimension at most C(k+1)ⁿ at level k and with each operator raising the level by at most one.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodalgebraicbundlegrowth)

</details>

<a name="periodalgebraicbundlepush"></a>

<details>
<summary>Holonomicity of the relative de Rham complex · <code>PeriodAlgebraicBundlePush</code></summary>

[Lean source](../PeriodAlgebraicBundlePush.lean) · [Supporting files](../PeriodAlgebraicBundlePush/) · `SharpPeriods.AlgebraicBundlePush.verified`

For a holonomic Weyl module with n+r coordinate pairs over a field of characteristic zero, `Complex.deRham_holonomic` proves holonomicity of its relative de Rham cohomology for the projection dropping the first r coordinates. `Complex.direct` applies to any square-zero coefficient complex on which all coordinate pairs act by chain maps. It requires holonomicity only for the input cohomology.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodalgebraicbundlepush)

</details>

<a name="periodalgebraicbundleshear"></a>

<details>
<summary>Frobenius relations for polynomial graph modules · <code>PeriodAlgebraicBundleShear</code></summary>

[Lean source](../PeriodAlgebraicBundleShear.lean) · [Supporting files](../PeriodAlgebraicBundleShear/) · `SharpPeriods.AlgebraicBundleShear.verified`

* `Conjugate.power` computes a prime power in a ring in which the prime
  vanishes. Successive commutators with the potential cancel all
  intermediate coefficients in the power expansion.
* `Conic.eliminate` first passes to a prime that preserves any proposed
  algebraically independent projection.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodalgebraicbundleshear)

</details>

<a name="periodalgebraicbundlenode"></a>

<details>
<summary>Arithmetic origin of an ordinary affine node · <code>PeriodAlgebraicBundleNode</code></summary>

[Lean source](../PeriodAlgebraicBundleNode.lean) · [Supporting files](../PeriodAlgebraicBundleNode/) · `SharpPeriods.AlgebraicBundleNode.verified`

`Images` iterates integration and restriction along distinct Weyl
coordinates. Applying this to a Jacobian residue produces a
differential submodule of the chart ring with polynomial growth
and the integral Frobenius criterion.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodalgebraicbundlenode)

</details>

<a name="periodalgebraicbundlegrid"></a>

<details>
<summary>Arithmetic descent and cohomological comparison · <code>PeriodAlgebraicBundleGrid</code></summary>

[Lean source](../PeriodAlgebraicBundleGrid.lean) · [Supporting files](../PeriodAlgebraicBundleGrid/)

`SharpPeriods.AlgebraicBundleGrid.verified` proves the two assertions in `Claims` for finite filtrations. A `Layers` object presents a complex as a finite list of rows whose differential is triangular. Each diagonal differential can be rescaled by a prescribed nonzero complex number.

[PeriodAlgebraicBundleGrid/Descent](../PeriodAlgebraicBundleGrid/Descent.lean) · [PeriodAlgebraicBundleGrid/Assembly](../PeriodAlgebraicBundleGrid/Assembly.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodalgebraicbundlegrid)

</details>

<a name="periodalgebraicbundlesaturated"></a>

<details>
<summary>Base change in finite filtrations · <code>PeriodAlgebraicBundleSaturated</code></summary>

[Lean source](../PeriodAlgebraicBundleSaturated.lean) · [Supporting files](../PeriodAlgebraicBundleSaturated/)

`SharpPeriods.AlgebraicBundleSaturated.verified` proves `Claims`. These are algebraic results about complexes with commuting scalar actions. The hypotheses concern only the individual rows.

`Data.Test` asserts that the induced map identifies cohomology after scalar extension to the given common ring on both sides.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodalgebraicbundlesaturated)

</details>

## Extension from coordinate lines

The [extension criterion](#periodalgebraicbundleapproach) uses limits along lines to obtain regular sections. Read [the homological degree test](#periodalgebraicbundleaxial) for the hypotheses on neighboring degrees that justify taking those limits.

<a name="periodalgebraicbundleline"></a>

<details>
<summary>Algebraic base change along a line · <code>PeriodAlgebraicBundleLine</code></summary>

[Lean source](../PeriodAlgebraicBundleLine.lean) · [Supporting files](../PeriodAlgebraicBundleLine/)

The closed statement is `SharpPeriods.AlgebraicBundleLine.Claims`, proved by `verified`.

A sheet consists of polynomial equations on finitely many generators of an affine algebra and coordinate polynomials that complete the equations to a square Jacobian with invertible determinant.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodalgebraicbundleline)

</details>

<a name="periodalgebraicbundlelimits"></a>

<details>
<summary>Limits of transported fiber integrals · <code>PeriodAlgebraicBundleLimits</code></summary>

[Lean source](../PeriodAlgebraicBundleLimits.lean) · [Supporting files](../PeriodAlgebraicBundleLimits/) · `SharpPeriods.AlgebraicBundleLimits`

The closed proposition `Claims`
and proof `verified` give the continuity criterion `continuity`.

A path with a continuous time coordinate can be split at any time into
two consecutive segments.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodalgebraicbundlelimits)

</details>

<a name="periodalgebraicbundletruncation"></a>

<details>
<summary>Limits of relative Kähler integrals on coordinate lines · <code>PeriodAlgebraicBundleTruncation</code></summary>

[Lean source](../PeriodAlgebraicBundleTruncation.lean) · [Supporting files](../PeriodAlgebraicBundleTruncation/) · `SharpPeriods.AlgebraicBundleTruncation`

The closed proposition `Claims`
and proof `verified` give the main theorem `limit`.

A finite diagram has affine degreewise rings over a parameter algebra
equipped with a differential coordinate frame.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodalgebraicbundletruncation)

</details>

<a name="periodalgebraicbundleaxial"></a>

<details>
<summary>Homological degrees in the axial limit · <code>PeriodAlgebraicBundleAxial</code></summary>

[Lean source](../PeriodAlgebraicBundleAxial.lean)

`SharpPeriods.AlgebraicBundleAxial.verified` proves `Claims`.
In extending a generically regular degree-`k` period to a
whole chart, it suffices to know surjectivity in degree `k+1`
for first-fiber inclusions over paths. The transport for
degree `k` is included in `Behaves`.

`primitive` projects a truncated Stokes cocycle to one degree
before testing its cohomology class. `continuous` uses such
primitives and finitely supported evaluations. `continuity`
transfers that limit to graded relative Kähler cohomology.
This refinement permits the use of truncated algebraic hypercovers.

</details>

<a name="periodalgebraicbundleextension"></a>

<details>
<summary>Removing poles by limits along coordinate axes · <code>PeriodAlgebraicBundleExtension</code></summary>

[Lean source](../PeriodAlgebraicBundleExtension.lean) · `SharpPeriods.AlgebraicBundleExtension`

The closed proposition `Claims`
and proof `verified` give the main theorem `extend`.

On the complex points of a smooth affine scheme with an étale coordinate
frame, suppose that a scalar function is generically regular on every
component. At every point and along each coordinate axis, suppose that
the function tends to its value at that point along some sequence of
nonzero coordinate displacements tending to zero. Then the function is
the evaluation of a unique element of the coordinate ring.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodalgebraicbundleextension)

</details>

<a name="periodalgebraicbundleapproach"></a>

<details>
<summary>From limits on a line to sections on an affine chart · <code>PeriodAlgebraicBundleApproach</code></summary>

[Lean source](../PeriodAlgebraicBundleApproach.lean) · [Supporting files](../PeriodAlgebraicBundleApproach/)

The closed proposition
`SharpPeriods.AlgebraicBundleApproach.Claims` and its proof
`verified` give the criterion `extend`.

A period of any relative diagram class is written in a frame on the
dual of fiber homology. The hypothesis `Behaves` asks that initial
cycles admit local parallel continuations whose frame coordinates
are continuous at the initial point. The other inputs are surjectivity
on homology over pulled-back paths and generic regularity of the
coefficients on each component. The output is a unique vector over
the base coordinate ring that evaluates to the given period on every
cycle at every complex point.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodalgebraicbundleapproach)

</details>

## Singular diagrams and completed classes

The [completed Čech complex](#periodalgebraicbundlecompleted) represents classes on a singular pair. Track a class through a smooth affine resolution and check how its covariant derivative is computed on a representative of the [original diagram](#periodalgebraicbundlecovariant).

<a name="periodalgebraicbundlecech"></a>

<details>
<summary>Actual Čech pairs and the weighted diagram pairing · <code>PeriodAlgebraicBundleCech</code></summary>

[Lean source](../PeriodAlgebraicBundleCech.lean) · [Supporting files](../PeriodAlgebraicBundleCech/)

For a family of pairs over an affine base, the coordinate rings of the intersections define `diagram`. The signs and cancellation come from ordinary ordered Čech restrictions, including the relative vertex. The Hartshorne class restricts along the polynomial ambient presentation to the intersection rings. At these rings the defining ideal is zero, so first jets determine ordinary relative forms uniquely. Differentiation uses a lift one order higher. `class_eq` identifies the resulting graded Kähler class independently of the cochain representative.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodalgebraicbundlecech)

</details>

<a name="periodalgebraicbundlecompleted"></a>

<details>
<summary>Graded cohomology of a completed Čech pair · <code>PeriodAlgebraicBundleCompleted</code></summary>

[Lean source](../PeriodAlgebraicBundleCompleted.lean) · [Supporting files](../PeriodAlgebraicBundleCompleted/)

`SharpPeriods.AlgebraicBundleCompleted.verified` splits the cohomology of each total degree into and out of the ungraded total complex. The construction uses the signed Čech differential and the relative exterior derivative of the completed forms.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodalgebraicbundlecompleted)

</details>

<a name="periodalgebraicbundleordinary"></a>

<details>
<summary>Completed and ordinary intersection classes · <code>PeriodAlgebraicBundleOrdinary</code></summary>

[Lean source](../PeriodAlgebraicBundleOrdinary.lean)

`SharpPeriods.AlgebraicBundleOrdinary.verified` proves `Claims`.
On an intersection whose defining ideal is zero, every adic jet
is represented by an ordinary form. The maps `complete` and
`AlgebraicBundleCech.ordinary` are inverse in every degree.
`equiv` passes to the Kähler complex in total degree `k`, including
the base-linear structure. If the intersection algebras are formally
smooth over the base, `comparison` also identifies the cohomology
computed on any of the polynomial ambient presentations by the
formal Poincaré lemma. This is the same map used in
`AlgebraicBundleCech.period` to evaluate the intrinsic period.

</details>

<a name="periodalgebraicbundlehypercover"></a>

<details>
<summary>Isomorphism on smooth affine resolutions of singular pairs · <code>PeriodAlgebraicBundleHypercover</code></summary>

[Lean source](../PeriodAlgebraicBundleHypercover.lean) · [Supporting files](../PeriodAlgebraicBundleHypercover/)

For any finite-type complex scheme morphism, any closed subspace of the source, and any degree bound, `SharpPeriods.AlgebraicBundleHypercover.comparison_all` produces a finite frontier partition of the base. Each stratum comes with an explicit truncated smooth affine hypercover of the pair over an affine site of the base and a Cartesian restriction of its diagram to the stratum. One diagram and one partition work simultaneously in all degrees up to the bound.

[PeriodAlgebraicBundleHypercover/Chart](../PeriodAlgebraicBundleHypercover/Chart.lean) · [PeriodAlgebraicBundleHypercover/Sections](../PeriodAlgebraicBundleHypercover/Sections.lean) · [PeriodAlgebraicBundleHypercover/Partition](../PeriodAlgebraicBundleHypercover/Partition.lean) · [periodalgebraicbundlecovariant](#periodalgebraicbundlecovariant) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodalgebraicbundlehypercover)

</details>

<a name="periodalgebraicbundleorigin"></a>

<details>
<summary>Algebraizing diagram classes in a regular realization · <code>PeriodAlgebraicBundleOrigin</code></summary>

[Lean source](../PeriodAlgebraicBundleOrigin.lean) · [Supporting files](../PeriodAlgebraicBundleOrigin/)

A class of the finite weighted diagram may be represented, generically, by a class of another diagram with smooth absolute terms. `Origin` records this replacement by a linear homology identification, its backward compatibility with transport, and equality of the two integration pairings. `smooth` takes the same diagram whenever its terms are already smooth.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodalgebraicbundleorigin)

</details>

<a name="periodalgebraicbundlehorizontal"></a>

<details>
<summary>Singular diagrams and the connection · <code>PeriodAlgebraicBundleHorizontal</code></summary>

[Lean source](../PeriodAlgebraicBundleHorizontal.lean) · [Supporting files](../PeriodAlgebraicBundleHorizontal/)

The comparison on a smooth parameter chart sends a relative Kähler cocycle to the regular coordinates of its period functional. In a singular diagram a relative cocycle need not have a Gauss–Manin derivative in the ordinary Kähler complex. Whenever absolute cochains describe the derivative, `SharpPeriods.AlgebraicBundleHorizontal.derivative` proves the corresponding covariant derivative identity on the entire chart. Such cochains exist for the reduction of any intrinsic completed class by `AlgebraicBundleWitness.intrinsic`.

[PeriodAlgebraicBundleHorizontal/Pull](../PeriodAlgebraicBundleHorizontal/Pull.lean) · [PeriodAlgebraicBundleHorizontal/Comparison](../PeriodAlgebraicBundleHorizontal/Comparison.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodalgebraicbundlehorizontal)

</details>

<a name="periodalgebraicbundleclosed"></a>

<details>
<summary>Completed classes on a smooth affine stratum · <code>PeriodAlgebraicBundleClosed</code></summary>

[Lean source](../PeriodAlgebraicBundleClosed.lean) · [Supporting files](../PeriodAlgebraicBundleClosed/)

`SharpPeriods.AlgebraicBundleClosed.verified` identifies the completed relative Čech cohomology of a singular diagram with any regular algebraic model of its Betti cohomology. It gives a unique linear equivalence on the whole chart, preserving the period evaluation and the covariant derivative in every direction. The base must be smooth with a coframe. The hypotheses include `AlgebraicBundleEnvelope.Piecewise`, a model in the degree under study and local models in lower degrees.

[periodalgebraicbundleintersections](#periodalgebraicbundleintersections) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodalgebraicbundleclosed)

</details>

<a name="periodalgebraicbundlecovariant"></a>

<details>
<summary>The completed relative class and its covariant derivative · <code>PeriodAlgebraicBundleCovariant</code></summary>

[Lean source](../PeriodAlgebraicBundleCovariant.lean) · [Supporting files](../PeriodAlgebraicBundleCovariant/)

Fix an arbitrary algebraic pair on a smooth homologically stable stratum and a regular algebraic realization of its Betti direct image. Fix a connection chart and **any** intrinsic affine-cover presentation over that chart. `SharpPeriods.AlgebraicBundleCovariant.comparison` constructs a unique linear map from the completed relative de Rham cohomology into the sections of the realization. Its evaluations are exactly the intrinsic periods on every fiber. It intertwines the algebraic Gauss–Manin connection for every vector field and therefore also the full left action of algebraic differential operators.

[PeriodAlgebraicBundleCovariant/Operators](../PeriodAlgebraicBundleCovariant/Operators.lean) · [PeriodAlgebraicBundleCovariant/Image](../PeriodAlgebraicBundleCovariant/Image.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodalgebraicbundlecovariant)

</details>

## Geometric criteria for a perfect pairing

Read the [support condition](#periodalgebraicbundlesupport) on the defining ideals. Unions and contractions supply examples, including weighted cones. The [local atlas criterion](#periodalgebraicbundlesupportedatlas) applies the tests to intersections over the base.

<a name="periodalgebraicbundlesupport"></a>

<details>
<summary>A perfect pairing for completed Čech cohomology · <code>PeriodAlgebraicBundleSupport</code></summary>

[Lean source](../PeriodAlgebraicBundleSupport.lean)

`SharpPeriods.AlgebraicBundleSupport.verified` asserts that integration identifies the completed algebraic cohomology of a compatible polynomial presentation with the complex dual of singular diagram homology, in each degree. The base is a point. No smoothness of the diagram algebras is imposed. The defining ideals of the presentation must satisfy `AlgebraicBundleMotion.Supported`, which permits closed unions and contractions as well as smooth supports.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodalgebraicbundlesupport)

</details>

<a name="periodalgebraicbundleunion"></a>

<details>
<summary>Hartshorne comparison for closed unions · <code>PeriodAlgebraicBundleUnion</code></summary>

[Lean source](../PeriodAlgebraicBundleUnion.lean) · [Supporting files](../PeriodAlgebraicBundleUnion/) · `SharpPeriods.AlgebraicBundleUnion.verified`

In a smooth affine complex ambient scheme, integration from the ideal-adically completed algebraic de Rham complex is an isomorphism on cohomology of the singular closed support, if it is a finite union of closed pieces with smooth reduced intersections. The ambient complex and the forms may be chosen in any smooth affine embedding. The more general inductive criterion `Pieces` allows further decompositions of the intersections.

[periodcochains](#periodcochains) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodalgebraicbundleunion)

</details>

<a name="periodformalmotion"></a>

<details>
<summary>Deformations and partial detection of singular periods · <code>PeriodFormalMotion</code></summary>

[Lean source](../PeriodFormalMotion.lean) · [Supporting files](../PeriodFormalMotion/)

Import `PeriodFormalMotion` for the closed statements
`SharpPeriods.FormalMotion.verified` and
`SharpPeriods.FormalMotion.Detection.verified`.

**Deformations**

`invariant` compares the endpoint actions of a family of ring
homomorphisms preserving the ideals and the incidence maps of a
finite algebraic covering. The parameter dependence is specified
by `Homotopy.Flow`. The proof chooses linear sections on the
generating charts and extends them to compatible polynomial lifts.
The completed cohomology groups therefore need no ambient smoothness
assumption on the given presentation.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodformalmotion)

</details>

<a name="periodalgebraicbundlemotion"></a>

<details>
<summary>Formal and topological contractions · <code>PeriodAlgebraicBundleMotion</code></summary>

[Lean source](../PeriodAlgebraicBundleMotion.lean)

`SharpPeriods.AlgebraicBundleMotion.Contraction K I J` gives the ideal inclusion for a smaller closed locus, and a family of algebra endomorphisms over the base. Each endomorphism preserves both ideals. The family joins the identity to a map into the smaller locus. Every element moves by a finite linear combination with continuously differentiable complex coefficients.

[periodalgebraicbundlesupportedatlas](#periodalgebraicbundlesupportedatlas) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodalgebraicbundlemotion)

</details>

<a name="periodalgebraicbundlecone"></a>

<details>
<summary>Weighted homogeneous equations · <code>PeriodAlgebraicBundleCone</code></summary>

[Lean source](../PeriodAlgebraicBundleCone.lean)

`SharpPeriods.AlgebraicBundleCone.verified` puts affine families of weighted cones in the class `AlgebraicBundleMotion.Supported`. Positive weights and an ideal generated by equations of positive weighted degree suffice. Coefficients may vary in the base ring. With weights allowed to vanish, homogeneous generation suffices if the ideal of the locus cut out by the strictly positive variables is itself supported.

[periodalgebraicbundlesupportedaffine](#periodalgebraicbundlesupportedaffine) · [periodalgebraicbundletower](#periodalgebraicbundletower) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodalgebraicbundlecone)

</details>

<a name="periodalgebraicbundletower"></a>

<details>
<summary>Iterated cones over varying centers · <code>PeriodAlgebraicBundleTower</code></summary>

[Lean source](../PeriodAlgebraicBundleTower.lean)

`SharpPeriods.AlgebraicBundleTower.verified` applies to affine pairs whose source and marking independently admit descriptions as weighted cones over supported centers. For either algebra, `OverCenter` gives a coefficient algebra over the base, a presentation by positively weighted variables and an ideal generated by homogeneous equations of positive weighted degree. The center can for example be smooth over the base, a union with smooth intersections, or another cone. The marking inclusion need not intertwine the cone scalings.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodalgebraicbundletower)

</details>

<a name="periodalgebraicbundlesupportchange"></a>

<details>
<summary>Algebraic base change of supports · <code>PeriodAlgebraicBundleSupportChange</code></summary>

[Lean source](../PeriodAlgebraicBundleSupportChange.lean)

`SharpPeriods.AlgebraicBundleSupportChange.verified` transfers the support criterion on the whole spectrum through a pushout of complex algebras. `equiv` treats algebra isomorphisms. `support` and `whole` treat the tensor product, including the contraction case. The proof handles unions up to radical and needs no flatness of the base change.

This module transports a geometric sufficient condition. It does not assert that cohomology commutes with arbitrary base change.

</details>

<a name="periodalgebraicbundleenvelope"></a>

<details>
<summary>Base change of polynomial presentations · <code>PeriodAlgebraicBundleEnvelope</code></summary>

[Lean source](../PeriodAlgebraicBundleEnvelope.lean)

`SharpPeriods.AlgebraicBundleEnvelope.verified` relates the completed complex of a compatible polynomial presentation to the ordinary relative Kähler complex of the original affine diagram. The input diagram has zero defining ideal at each node and may have singular coordinate algebras.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodalgebraicbundleenvelope)

</details>

<a name="periodalgebraicbundlerestrictionbasis"></a>

<details>
<summary>Specialization of completed cohomology · <code>PeriodAlgebraicBundleRestrictionBasis</code></summary>

[Lean source](../PeriodAlgebraicBundleRestrictionBasis.lean)

`SharpPeriods.AlgebraicBundleRestrictionBasis.verified` constructs a generic principal open with an algebraic frame of completed Čech cohomology on a smooth integral base with a coframe. On a smooth base where total cohomology is free, any given frame in an individual degree yields bijective Betti period rows at every complex point. The assertion applies under the hypothesis `AlgebraicBundleEnvelope.Piecewise` on supported intersections, allowing unions and contractions.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodalgebraicbundlerestrictionbasis)

</details>

<a name="periodalgebraicbundlesupportedaffine"></a>

<details>
<summary>A pair specified by a ring and an ideal · <code>PeriodAlgebraicBundleSupportedAffine</code></summary>

[Lean source](../PeriodAlgebraicBundleSupportedAffine.lean)

For an affine pair defined by an ideal $I\subset R$ over a finite type affine complex base, require the support conditions at the zero ideals of $R$ and $R/I$. With smooth base and stable Betti transport, integration identifies the intrinsic relative differential module with every regular realization.

[periodalgebraicbundlesupportedpull](#periodalgebraicbundlesupportedpull) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodalgebraicbundlesupportedaffine)

</details>

<a name="periodalgebraicbundlesupportedatlas"></a>

<details>
<summary>Local affine criteria for the original family · <code>PeriodAlgebraicBundleSupportedAtlas</code></summary>

[Lean source](../PeriodAlgebraicBundleSupportedAtlas.lean)

`SharpPeriods.AlgebraicBundleSupportedAtlas.Around p i` asks for one suitable atlas on some affine neighborhood of each scheme point of the base. In this atlas the coordinate ring of each nonempty Čech intersection and each intersection with the closed marking must satisfy `AlgebraicBundleMotion.Supported` at the zero ideal. No compatible contraction of the entire diagram is required.

[periodalgebraicbundlesupportedpull](#periodalgebraicbundlesupportedpull) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodalgebraicbundlesupportedatlas)

</details>

<a name="periodalgebraicbundlesupportedpull"></a>

<details>
<summary>A single partition in every degree · <code>PeriodAlgebraicBundleSupportedPull</code></summary>

[Lean source](../PeriodAlgebraicBundleSupportedPull.lean)

`SharpPeriods.AlgebraicBundleSupportedPull.verified` proves that a locally supported affine atlas survives arbitrary base change to a locally finite type complex scheme. `Step` describes Cartesian schemes for the total space and the closed marking with a commuting map of pairs. `Step.diagram` and `Step.around` work with affine opens chosen independently on the two bases.

[periodalgebraicbundlesupportedatlas](#periodalgebraicbundlesupportedatlas) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodalgebraicbundlesupportedpull)

</details>

## The intrinsic sheaf and the regular realization

[Realizing each intrinsic class](#periodalgebraicbundleclasses) gives its value on every relative cycle. To obtain an isomorphism on the whole sheaf, look for extra geometry such as [smooth intersections](#periodalgebraicbundleintersections).

<a name="periodalgebraicbundleclasses"></a>

<details>
<summary>Intrinsic classes in a geometric Gauss–Manin bundle · <code>PeriodAlgebraicBundleClasses</code></summary>

[Lean source](../PeriodAlgebraicBundleClasses.lean) · [Supporting files](../PeriodAlgebraicBundleClasses/)

Let `P` be a separated family of pairs on a smooth stratum with stable relative Betti comparison. The total space and marking may be singular. For an arbitrary Zariski open and an arbitrary section of the sheaf of intrinsic Hartshorne classes, `realizes` produces the unique algebraic bundle section of any regular-singular realization whose period agrees at every complex point and on every relative Betti cycle. `canonical` gives this conclusion for the [constructed Gauss–Manin bundle](periods.md#periodgeometricglobal) at any shift.

[perioddiagramstack](#perioddiagramstack) · [periodalgebraicbundleorigin](#periodalgebraicbundleorigin) · [periodalgebraicbundlecech](#periodalgebraicbundlecech) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodalgebraicbundleclasses)

</details>

<a name="periodformalcomparison"></a>

<details>
<summary>Formal Gauss–Manin comparison for smooth pairs · <code>PeriodFormalComparison</code></summary>

[Lean source](../PeriodFormalComparison.lean) · [Supporting files](../PeriodFormalComparison/)

Import `PeriodFormalComparison` for the bundled theorem
`SharpPeriods.FormalComparison.verified`.

A `Probe` maps a finite smooth diagram to an algebraic pair.
The maps on affine rings are natural and annihilate the ideals.
The Čech indices and their incidences match up to relabeling
and signs. The algebraic pair may be singular.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodformalcomparison)

</details>

<a name="periodalgebraicbundleintrinsic"></a>

<details>
<summary>Integration on the intrinsic sheaf · <code>PeriodAlgebraicBundleIntrinsic</code></summary>

[Lean source](../PeriodAlgebraicBundleIntrinsic.lean) · `SharpPeriods.AlgebraicBundleIntrinsic.verified`

For a homologically stable family over a smooth complex scheme, assume
the total family is separated over the base and both it and its
closed marking are smooth over the base. Integration then gives a
unique isomorphism from the sheaf of local completed de Rham
classes to the underlying sheaf of sections of **any** regular
singular algebraic realization of the relative Betti cohomology.
`canonical` applies to the constructed realization for any choice of
shift. The isomorphism holds over the whole base.

[periodalgebraicbundleclasses](#periodalgebraicbundleclasses) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodalgebraicbundleintrinsic)

</details>

<a name="periodalgebraicbundleintersections"></a>

<details>
<summary>Intrinsic comparison for singular pairs with smooth closed intersections · <code>PeriodAlgebraicBundleIntersections</code></summary>

[Lean source](../PeriodAlgebraicBundleIntersections.lean)

`SharpPeriods.AlgebraicBundleIntersections.verified` proves a unique isomorphism of genuine algebraic left D-modules from the intrinsic completed relative de Rham sheaf to the constructed Betti realization and to any regular-singular realization of the same degree. Its evaluation on every Zariski open agrees with integration of the original completed classes.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodalgebraicbundleintersections)

</details>

<a name="periodalgebraicbundlereduced"></a>

<details>
<summary>Comparison after reduction · <code>PeriodAlgebraicBundleReduced</code></summary>

[Lean source](../PeriodAlgebraicBundleReduced.lean) · [Supporting files](../PeriodAlgebraicBundleReduced/) · `SharpPeriods.AlgebraicBundleReduced.verified`

The base is a smooth stratum carrying the homologically locally constant pair of `GeometricPeriods.Pair`. The source morphism is separated and locally of finite type. No smoothness of the original terms, reducedness, or bound on the nilpotents is required.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodalgebraicbundlereduced)

</details>

<a name="periodalgebraicbundleactual"></a>

<details>
<summary>The analytic de Rham comparison for the intrinsic scheme sheaf · <code>PeriodAlgebraicBundleActual</code></summary>

[Lean source](../PeriodAlgebraicBundleActual.lean)

`SharpPeriods.AlgebraicBundleActual.Actual P d` refers to the intrinsic sheaf of completed relative classes of the given family P, with its canonical flat connection. It asserts finite local freeness, the derived analytic de Rham comparison with the relative Betti cohomology sheaf shifted by d, global nilpotence, regular singularities and rational residue exponents on curve tests. The identity on the given module computes the period of every intrinsic section on every open.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodalgebraicbundleactual)

</details>

## Original sections under change of base

[The horizontal map](#periodalgebraicbundleactualsections) takes a section on the original base to the realization for the pulled-back family. The [kernel test](#periodalgebraicbundleactualkernel) detects equality of all period values, even when the original base is singular or nonreduced.

<a name="periodalgebraicbundleactualbase"></a>

<details>
<summary>Original classes on an arbitrary Betti stratum · <code>PeriodAlgebraicBundleActualBase</code></summary>

[Lean source](../PeriodAlgebraicBundleActualBase.lean)

For a separated finite type complex pair, an intrinsic section of completed relative cohomology induces a unique section of every regular realization after base change from a smooth scheme on which Betti transport is stable. The original base need satisfy neither hypothesis.

[periodalgebraicbundleactualsections](#periodalgebraicbundleactualsections) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodalgebraicbundleactualbase)

</details>

<a name="periodalgebraicbundleactualchange"></a>

<details>
<summary>Algebraic base change of a local completed representative · <code>PeriodAlgebraicBundleActualChange</code></summary>

[Lean source](../PeriodAlgebraicBundleActualChange.lean)

`SharpPeriods.AlgebraicBundleActualChange.verified` follows a completed relative class on the **original family** through any morphism of locally finite type complex bases. The family map must be separated and locally of finite type and its marking must be closed. Neither base smoothness nor homological stability is required here.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodalgebraicbundleactualchange)

</details>

<a name="periodalgebraicbundleactualpairing"></a>

<details>
<summary>Intrinsic base change on every Čech representative · <code>PeriodAlgebraicBundleActualPairing</code></summary>

[Lean source](../PeriodAlgebraicBundleActualPairing.lean) · [Supporting files](../PeriodAlgebraicBundleActualPairing/)

If integration identifies the new family's intrinsic cohomology sheaf with its regular Betti realization, base change of representatives induces a unique horizontal map to the pushforward. If both families have smooth, homologically stable bases and both comparisons hold, the adjoint pullback map is an isomorphism.

[PeriodAlgebraicBundleActualPairing/Pull](../PeriodAlgebraicBundleActualPairing/Pull.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodalgebraicbundleactualpairing)

</details>

<a name="periodalgebraicbundleactualpull"></a>

<details>
<summary>Intrinsic comparison and pullback on smooth strata · <code>PeriodAlgebraicBundleActualPull</code></summary>

[Lean source](../PeriodAlgebraicBundleActualPull.lean)

`SharpPeriods.AlgebraicBundleActualPull.Pulls` gives the unique isomorphism from the scheme-module pullback of a completed relative sheaf to another completed relative sheaf. It is characterized by the integration pairing with actual cycles and the covariant derivative chain rule in algebraic coordinates. `inverse` applies to any two smooth homologically stable families with compatible Betti transport for which intrinsic comparison computes the entire bundle.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodalgebraicbundleactualpull)

</details>

<a name="periodalgebraicbundleactualsections"></a>

<details>
<summary>A horizontal morphism from the original relative sheaf · <code>PeriodAlgebraicBundleActualSections</code></summary>

[Lean source](../PeriodAlgebraicBundleActualSections.lean) · [Supporting files](../PeriodAlgebraicBundleActualSections/)

`SharpPeriods.AlgebraicBundleActualSections.verified` starts with a separated morphism of finite type complex schemes and a closed marking. The base may be singular or nonreduced. The source in the theorem is the **original** intrinsic relative cohomology sheaf, with its canonical connection. The target is the scheme-module pushforward of a regular algebraic realization of the relative Betti direct image of the **pulled-back family** on a smooth homologically stable base.

[PeriodAlgebraicBundleActualSections/Transfer](../PeriodAlgebraicBundleActualSections/Transfer.lean) · [periodalgebraicbundleactualpairing](#periodalgebraicbundleactualpairing) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodalgebraicbundleactualsections)

</details>

<a name="periodalgebraicbundleactualkernel"></a>

<details>
<summary>Detecting equality of the original periods · <code>PeriodAlgebraicBundleActualKernel</code></summary>

[Lean source](../PeriodAlgebraicBundleActualKernel.lean)

For a separated morphism of finite type complex schemes with a closed marking, `SharpPeriods.AlgebraicBundleActualKernel.verified` constructs a finite frontier partition carrying regular realizations in all degrees. The base may be singular, nonreduced, or unstable. The kernel and independence theorems work for **any** such partition and choice of regular realizations.

[periodalgebraicbundleactualsections](#periodalgebraicbundleactualsections) · [periodalgebraicbundlehypercover](#periodalgebraicbundlehypercover) · [periodalgebraicbundleactualpairing](#periodalgebraicbundleactualpairing) · [periodalgebraicbundletower](#periodalgebraicbundletower) · [periodalgebraicbundleintersections](#periodalgebraicbundleintersections) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/comparison.md#periodalgebraicbundleactualkernel)

</details>
