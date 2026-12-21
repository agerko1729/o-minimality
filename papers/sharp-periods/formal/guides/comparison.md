# Betti and de Rham comparison for pairs

[Guides by topic](../README.md#guides-by-topic) · [Module index](modules.md) · [Proof of Theorem 1.1](../../../../docs/SharpPeriods.md)

What identifies an integral of an algebraic form with the value of a section of the period bundle? Follow the [relative Betti system](#periodrelativebetti) through its [regular realization](#periodrelativebettirealization). Then follow an [original algebraic class](#periodalgebraicbundleactualsections) to the section that computes its values on cycles.

There are two different isomorphism questions. Does restriction to the stratum commute with the original direct image? Does integration identify the entire completed de Rham sheaf with the regular realization? The [base change](#periodrelativebettibasechange) and [intrinsic comparison](#periodalgebraicbundleactual) results give the respective hypotheses. For applications to scalar graphs, see [the presentation bounds](periods.md#periodrealized).

## Topics

Choose a topic, then expand a note for the hypotheses, results and Lean files.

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

- `change` identifies complex singular homology with scalar extension
  of the integral functor. The proof passes through the relative
  cokernel complex. Flatness then gives the isomorphism on homology.
- `cohom` is cohomology of the dual of the corresponding singular
  chain complex. `identify` gives the natural Kronecker isomorphism
  over ℂ. `Kronecker.eval` computes it on cycles and cocycles.
- `include_eval` characterizes change of coefficients in cohomology
  by evaluation on integral homology. `cohomology_lattice` identifies
  its image with the functionals integral on integral cycles.
  `torsion_kernel` identifies its kernel with torsion when integral
  homology in the preceding degree is finitely generated.
- `Principal.submodule_free` handles the infinite rank of singular
  chains. Well-ordered elimination gives a basis over any principal
  ideal domain. `Principal.multiple` extends a nonzero multiple of
  the identity across a finitely generated quotient.

**Finiteness and local products**

`finite_fibers` proves finite generation in every degree for a finite-type
complex source and a closed subscheme. Neither smoothness nor separatedness
is needed. Compactness of the underlying scheme means quasi-compactness in
the Zariski topology. The proof uses integral subdivision, an open-cover
argument with the common boundary on the overlap, and a finite cover of
the barycentric subdivision by stars. A finite affine open cover reduces
the nonaffine case to semialgebraic sets, including all multiple
intersections. The relative homology sequence finishes the proof.

`contracts_scheme` proves local contractibility of the analytic point
space of any scheme locally of finite type over ℂ. The local system
statement assumes that the family of pairs is topologically locally
trivial over the stratum. `Family.Trivializes` asks for jointly continuous
products with continuous inverse. The flat germs are defined by pairing
with classes transported along paths. Their definition makes no choice
of local products. `Family.carries_iff` identifies parallelism in the
dual system with equality in the homology of the pullback along the path.
`Family.endpoint` gives the unique lift when the endpoints are identified.

**Comparison with the algebraic connection**

`Family.cohomologySheaf` identifies the cohomology of the degreewise
sheafified relative singular cochain complex on analytic base neighborhoods
with the sheaf of flat classes. `Family.representative` computes the map
on neighborhood representatives by restriction to the fiber.

For a smooth stratum and a locally free algebraic connection of finite
type, `fromDerived` takes a shifted derived comparison with the analytic
de Rham complex. `local_image` describes the resulting map on representatives.
`dual`, `eval_class` and `parallel_iff` identify every actual complex
relative homology class, the value of each algebraic section on it, and
horizontal transport in both directions. `realizable_iff` gives the
converse by the analytic resolution. These results use the de Rham
comparison as input. They do not construct a mixed Hodge module or
deduce local triviality of a pair on a prescribed stratum.

</details>

<a name="periodrelativebettilocal"></a>

<details>
<summary>The intrinsic relative Betti system on algebraic strata · <code>PeriodRelativeBettiLocal</code></summary>

[Lean source](../PeriodRelativeBettiLocal.lean) · [Supporting files](../PeriodRelativeBettiLocal/)

`SharpPeriods.RelativeBetti.Local.verified : Claims` combines an unconditional algebraic stratification theorem with a comparison theorem for a connection realizing the resulting sheaf.

**Unconditional conclusions**

For any finite list of morphisms of finite-type complex schemes with closed relative subschemes, `simultaneous` constructs a common partition of the base into smooth affine immersed strata, with the frontier condition. Every finite-type base change with image inside a single stratum satisfies `Conclusion`, in every degree. In particular this holds on the stratum itself. Separatedness, properness and smoothness of the input pairs are unnecessary.

* The inclusion of each fiber over a basis of analytic neighborhoods and into pullbacks along paths induces isomorphisms on actual integral relative singular homology.
* The cohomology of the derived direct image of the shifted cone of the restriction of constant sheaves is the sheaf of flat relative Betti classes. Restriction to a fiber induces the stalk identification. The construction uses the pair obtained **after base change**.
* The flat lattice is exactly the image of integral singular cohomology. Its kernel under the coefficient map is torsion, as proved in [PeriodRelativeBetti](#periodrelativebetti).
* Parallel transport of homology classes is equivalent to equality of their images in the homology of the path pullback. Each initial class has a unique lift.

The proof combines [algebraic stratification](#periodrelativebettigeometric), [integral descent](#periodrelativebettidescent), and [the singular cochain model of the derived image](#periodrelativebettiimage). The condition `Stable` accepts either topological local products or the weaker homological input `Invariant`. The stratification theorem proves `Invariant`. Both criteria use the same flat sections, sheaf, lattice and evaluations.

**Comparison**

On a smooth base, for a supplied `AnalyticDR.Realizes` isomorphism between the analytic de Rham complex of a finite-rank connection and the corresponding shifted cohomology sheaf, `fromImage` identifies the actual relative classes with horizontal sections. `dual`, `evaluation`, `agrees_on_sections` and `transport` identify the duality pairing and flat motion of actual homology classes. The algebraic connection and its realization are inputs to this comparison. No such inputs are needed for the Betti stratification itself.

Special fibers of a nonproper map need not compute stalks of the unrestricted direct image on the ambient base. The assertions here concern the direct image of the restricted family.

</details>

<a name="periodrelativebettilocalsystem"></a>

<details>
<summary>Local systems of relative Betti cohomology · <code>PeriodRelativeBettiLocalSystem</code></summary>

[Lean source](../PeriodRelativeBettiLocalSystem.lean) · [Supporting files](../PeriodRelativeBettiLocalSystem/)

`SharpPeriods.RelativeBetti.LocalSystem.verified` combines the rational derived image, its complex Betti system and the integral cohomology lattice. One algebraic partition works for every degree and every pair in a finite family. The conclusions hold after pullback along any morphism of finite-type schemes whose image lies in one piece. The direct image is taken **after** that base change.

`rational` identifies the cohomology sheaf of the rational shifted cone with the flat complex fields taking rational values on integral cycles. `fiber` identifies its stalk with the rational cohomology of the scheme-theoretic fiber. `representative` evaluates a neighborhood class by ordinary restriction to the fiber. The rational vectors are precisely the rational span of the lattice arising from integral cohomology modulo torsion.

`charts` gives simultaneous local coordinates in all degrees. On each subopen, `trivialize` and `trivializeC` identify the sections with locally constant functions into fixed vector spaces. These identifications commute with restriction. The comparison between the rational and complex coordinates is the coefficient map of the inverse-image pair over the larger neighborhood. On the smaller neighborhood, integrality is membership in one fixed lattice.

</details>

<a name="periodrelativebettidescent"></a>

<details>
<summary>Integral descent for compatible product charts · <code>PeriodRelativeBettiDescent</code></summary>

[Lean source](../PeriodRelativeBettiDescent.lean) · [Supporting files](../PeriodRelativeBettiDescent/)

`SharpPeriods.RelativeBetti.Descent.verified : Claims` proves that the actual inclusion of any fiber into a pullback induces integral relative singular homology isomorphisms in every degree. The parameter space must be contractible and the pulled-back pair must have the finite product atlas of [PeriodRelativeBettiGeometric](#periodrelativebettigeometric). Once the atlas is given, the proof is purely topological.

The proof identifies homology equivalences of subspace inclusions with acyclicity of integral relative chains. Subdivision, a prism and filling on pairwise overlaps prove descent along finite open covers. Each chart contracts in its base coordinate. The chart homotopy works on every overlap and on the relative locus, even when the coordinate changes vary with the base. The two resulting absolute comparisons induce the relative one by Mathlib's short exact sequence of chain complexes.

The result concerns the ordinary singular chain complexes of both spaces, with no restriction to semialgebraic or piecewise smooth cycles.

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

`polynomials` applies this to any finite family of nonzero univariate
complex polynomials of fixed individual degrees with continuous
coefficients. Its discrete condition concerns only the number of
distinct roots of the product. It preserves the zero sets of all
labels, including at common and multiple roots.

**Proof**

* `Tracks` expresses the two parts of continuity in the Vietoris
  topology. `tracks_roots` proves these from the Cauchy bound for
  a polynomial and its factorization over the complex numbers.
* `update` is the identity plus a displacement of Lipschitz constant
  at most one half. The displacements use maxima of truncated cones
  over pairs of positions. At a sufficiently small scale they move
  separated points exactly, and they depend continuously on unordered
  configurations.
* `radius` and `tick` use distances to closed sets of bad scale
  choices. `move` is a composition of updates with a locally
  bounded number of steps wherever the scale is positive.
* `approaches` handles a vanishing scale at a stationary configuration.
  Updates stay inside disjoint small neighborhoods of its points.
  The resulting bound is uniform in the number of compositions.
* `next_lift` makes configurations of one more cardinality stationary
  after pulling them back through the preceding homeomorphisms.
  The stationary configurations from earlier steps remain fixed.

These results are topological. They assert no algebraicity,
semialgebraicity or quantitative complexity of the homeomorphisms.

</details>

<a name="periodrelativebettistrata"></a>

<details>
<summary>Algebraic tests for parametric isotopy · <code>PeriodRelativeBettiStrata</code></summary>

[Lean source](../PeriodRelativeBettiStrata.lean) · [Supporting files](../PeriodRelativeBettiStrata/)

`SharpPeriods.RelativeBetti.Strata.verified : Claims` combines a plane isotopy theorem, simultaneous lifting in complex affine space, the corresponding theorem for arbitrary finite-type affine complex schemes, and generic homotopy equivalence of fiber inclusions over the complex line.

**What is uniform**

For any finite list of polynomials in the fiber coordinates with coefficients in a finite-type complex algebra, `simultaneous` constructs a finite list of elements of the base algebra. The zero and nonzero statuses of these elements partition the Zariski space into locally closed subsets. Within any one pattern, any continuous homotopy with metric parameter space lifts to a family of ambient homeomorphisms starting at the identity. Forward and inverse maps are jointly continuous, and the homeomorphisms transport each polynomial zero locus separately. This is an existence result with no degree or cardinality estimate.

The proof uses algebraic constructibility of the tests for having a prescribed number of distinct complex roots. At each projection step it chooses a direction avoiding all nonvanishing highest homogeneous parts. One finite set of directions handles all specializations. The lower-dimensional lift preserves the number of distinct roots along each time path. The configuration extension theorem in [PeriodRelativeBettiMotion](#periodrelativebettimotion) permits collisions across parameters, which are needed even on a fixed base stratum.

**Intrinsic affine families**

`affine` works with any morphism of finite-type complex algebras and finite list of regular functions on the source scheme. It uses the pointwise topology on complex characters and lifts on entire fibers. The proof adds the graph and the equations of an affine presentation to the list of polynomial labels. It does not require properness, smoothness or reducedness.

`generic_line` gives a finite exceptional set for any regular function. `Good.inserts` shows that over every disjoint contractible subset of the complex line, the actual inclusion of any fiber into the inverse image is a homotopy equivalence. `Good.localized` retains that exceptional set after inverting a polynomial in the base coordinate wherever the polynomial does not vanish. The stronger `Mobile.parallel` constructs a whole product over a contractible metric parameter space mapping into a good set.

The lifts are continuous. No assertion of algebraicity, differentiability, or semialgebraicity of the homeomorphisms is needed here.

</details>

<a name="periodrelativebettigeometric"></a>

<details>
<summary>Algebraic stratification of relative scheme families · <code>PeriodRelativeBettiGeometric</code></summary>

[Lean source](../PeriodRelativeBettiGeometric.lean) · [Supporting files](../PeriodRelativeBettiGeometric/)

`SharpPeriods.RelativeBetti.Geometric.verified : Claims` gives a common finite algebraic stratification of the base of finitely many complex scheme pairs. Each morphism has finite-type complex source and target and a closed immersion specifying its relative part. The proof imposes no properness, separatedness or nonsingularity on the input schemes.

**The strata**

A `Piece` is a smooth affine complex scheme with a genuine immersion into the original base and nonempty image. A `Partition` records disjointness, coverage of *all* Zariski points, and the frontier condition. The closure of a piece is a union of pieces. The proof works by Noetherian induction. On a reduced closed subset inside an affine chart, it extracts a nonempty smooth affine open where the required finite tests have constant zero patterns. It refines the remaining partition along the closure of each preceding piece.

**What is trivialized**

`stratify_many` produces the stratification. For any continuous map from a contractible metric parameter space into the complex points of one stratum, `Supports` gives a finite open cover of the pullback family. Each member is homeomorphic to a product over the entire parameter space. In these coordinates the relative subset and membership in every other member of the cover are independent of the parameter. In particular every finite intersection and its relative part are products. The coordinate changes between different charts can vary with the parameter. The theorem does not assert a single homeomorphism trivializing the whole nonaffine family.

`Supports.restricted` gives the same assertion after arbitrary scheme-theoretic base change into a stratum. The geometric proof uses the complex-point fiber product homeomorphism and compatibility of the relative image. The finiteness and compactness instances for the base change are available under `open scoped SharpPeriods.RelativeBetti.Geometric`.

This result concerns the pair *after* restriction to a stratum. It makes no assertion identifying the stalks of a nonproper direct image on the ambient base with the cohomology of special fibers.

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

The proof uses finite covers by open stars on triangulated
semialgebraic sets and Mayer–Vietoris on affine intersections.
Degree-zero integral homology implies that each algebraic piece
has finitely many path components. On a component the relative
homology groups are isomorphic along paths, giving a uniform
bound over the whole base.

`Degrees.diagram` also bounds all nonvanishing degrees of any
fixed finite affine ring diagram simultaneously on its fibers.
This bound can exceed n. A truncated hypercover can have extra
classes above its comparison range. No numerical complexity
bound or identification of those extra classes is asserted.

</details>

<a name="periodrelativebettizero"></a>

<details>
<summary>Degree-zero geometric periods · <code>PeriodRelativeBettiZero</code></summary>

[Lean source](../PeriodRelativeBettiZero.lean) · [Supporting files](../PeriodRelativeBettiZero/)

The closed target is `SharpPeriods.RelativeBetti.Zero.verified` in [Theorem.lean](../PeriodRelativeBettiZero/Theorem.lean). For every stable geometric pair of degree zero on a smooth stratum, there are finitely many transport maps along paths between any two fixed points. In particular its monodromy is finite. The pairing on cohomology is the sum of products of component values. It is integral on the Betti lattice, symmetric, positive on a nonzero vector paired with its rational conjugate, and invariant under transport.

[Components.lean](../PeriodRelativeBettiZero/Components.lean) constructs the basis of relative zeroth homology over an arbitrary commutative ring. [Topology.lean](../PeriodRelativeBettiZero/Topology.lean) identifies the index set with Mathlib's ordinary path components disjoint from the marked image. [Mapping.lean](../PeriodRelativeBettiZero/Mapping.lean) identifies the integral and complex basis vectors under extension of scalars. In [Path.lean](../PeriodRelativeBettiZero/Path.lean) the two fiber inclusions into the pair over a path send surviving point classes to surviving point classes. Injectivity, equality of the images of transported classes, and linear independence recover the permutation. Finiteness follows from the finite generation of integral Betti homology.

[Dot.lean](../PeriodRelativeBettiZero/Dot.lean) shows that the conjugation fixed by the lattice acts by ordinary complex conjugation on component values. [Form.lean](../PeriodRelativeBettiZero/Form.lean) supplies `form P h` for the degree-zero equality `h`. The argument requires no Hodge or monodromy hypotheses. It uses stability and finiteness on each stratum.

</details>

<a name="periodrelativebettimonodromy"></a>

<details>
<summary>Local monodromy of relative Betti groups · <code>PeriodRelativeBettiMonodromy</code></summary>

[Lean source](../PeriodRelativeBettiMonodromy.lean) · [Supporting files](../PeriodRelativeBettiMonodromy/)

The audit target is `SharpPeriods.RelativeBetti.Monodromy.verified : Claims`.

For a geometric scheme pair on a smooth base, `geometric P f h γ` proves one `Conclusion` about the action of the loop `γ` mapped into the base by `f`. The pair carries the stability condition of `GeometricPeriods.Pair`. This condition is available for all degrees after restricting any finite family of finite-type pairs to the common smooth strata of `PerversePeriods.simultaneous`. The continuous map from the punctured disc need only agree near zero with an algebraic meromorphic germ in one affine open. The loop may be based anywhere on the disc and have any winding number. `place` produces such discs for a field-valued point at a curve trait, including valuations at infinity. The point need not extend over the valuation ring.

**Which operators satisfy the bound?**

Write $r$ for the complex dimension of the actual relative singular homology of the fiber, also the rational rank of the derived cohomology stalk. For every operator below, Lean proves

$$(T^{e(r)}-1)^r=0.$$

- `cycles` is transport of relative singular homology with complex coefficients. The two cycles have the same image in relative homology of the pair over the path. `forms` is the inverse dual.
- `moveQ` acts on the rational cohomology stalk of the actual derived direct image of the shifted relative cone. `cohomMove` acts on rational singular cohomology. `move_iff` and `cohom_iff` characterize both by restriction of one rational singular cohomology class on the pair over the path.
- `moveZ` acts on integral singular homology and satisfies the bound modulo torsion. `integer_iff` characterizes this transport by equality of the endpoint images, even before removing torsion. On the whole integral group, with torsion subgroup of cardinality $t$, the proved bound is $(T^{t! e(r)}-1)^{r+1}=0$.
- `Bound.weights` applies to transport on any supplied parallel weight subquotient. With rational graded data, `Bound.graded` uses the rank of that subquotient in both places in the formula.

**Why the exponent works**

The positive integer $e(r)$ is the least common multiple of **all** positive $d$ with $\varphi(d)\le r$. The finite calculation in `exponent` takes the lcm of those $d$ in $[1,2r]$, with empty lcm 1. Every positive prime power dividing an admissible order has totient at most $r$ and is itself at most $2r$. The full order can be larger. For example, $\varphi(6)=2$ and $6\gt 4$, but $2$ and $3$ already contribute the required factors. `controls` and `exponent_dvd` prove the precise lcm characterization.

**Proof and scope**

`chart_near` finds a differential chart at the generic point of the arc. The canonical regular algebraic comparison supplies the curve test, and a fundamental solution exists on the logarithmic covering. `cycles_deck` identifies the deck matrix with actual cycle transport in its frame. The integral Betti lattice gives an integral characteristic polynomial. Cyclotomic degrees and the characteristic polynomial give the bound. Path lifting and homotopy invariance extend it to every winding number. No Hodge filtrations, polarization, differential frame, compactification, or monodromy assumption are needed for the whole-fiber result. It is a local monodromy theorem at algebraic punctures. It imposes no such identity on general loops in the base.

</details>

<a name="periodrelativebettidisc"></a>

<details>
<summary>Local monodromy for relative algebraic families · <code>PeriodRelativeBettiDisc</code></summary>

[Lean source](../PeriodRelativeBettiDisc.lean) · [Supporting files](../PeriodRelativeBettiDisc/)

The audit target is `SharpPeriods.RelativeBetti.DiscMonodromy.verified : Claims`.

**The theorem on the original scheme pairs**

Let $S$ be a locally finite-type complex scheme immersed in a locally finite-type scheme $T$. Take any finite family of finite-type morphisms $X_j\to S$ and closed immersions $Y_j\hookrightarrow X_j$. Suppose a holomorphic germ in $T(\mathbb C)$ at zero meets $S$ at nonzero arguments arbitrarily close to zero. Then on every sufficiently small punctured disc it lifts uniquely to $S(\mathbb C)$. Every loop in the disc induces the local monodromy theorem on the **original** relative fibers, simultaneously for all $j$ and all degrees. This includes singular schemes, nonproper families and germs at infinity. No smoothness, local triviality, algebraicity of the germ, mixed Hodge structure or chosen stratification is required.

- `holomorphic` uses `HodgeComparison.Curve g 0`, meaning continuity and holomorphy checked by regular functions. `families` also permits a meromorphic germ in one affine open of $T$ with no specified limit.
- In `Diagram.Action`, complex and integral homology moves are characterized by equality of endpoint images in the pair over the loop. Rational cohomology moves are characterized by both endpoint restrictions of one rational singular cohomology class over that loop. The action is unique, commutes with change of coefficients and respects evaluation.
- In `Diagram.Works`, for complex homology, rational cohomology and integral homology modulo torsion, the operator $M$ satisfies $(M^{e(r)}-1)^r=0$. Here $r$ is the complex rank and $`e(r)=\operatorname{lcm}\{d\gt 0:\varphi(d)\le r\}`$. On full integral homology the proved identity is $(M^{t! e(r)}-1)^{r+1}=0$, with $t$ the size of the torsion subgroup. See [the exponent calculation](#periodrelativebettimonodromy).
- On a given smooth base with a stable pair, `puncture` allows every loop in the full parameter disc of a continuous map with a meromorphic germ. Its conclusion includes the rational stalk of the derived image and parallel weight subquotients. The small-radius qualification for arbitrary pairs allows for changes in fiber topology elsewhere on the disc.

**Why arbitrary analytic germs are included**

A meromorphic arc eventually has the same locally closed Zariski memberships as its field-valued generic point. A sufficiently small punctured disc therefore lies in one piece of the simultaneous Betti stratification. Residue field isomorphisms lift the generic point through the immersion. In a standard smooth chart, multiply the inverse Jacobian and Taylor remainder by sufficiently high powers of the disc parameter. The normalized implicit equation becomes the identity at zero. An analytic implicit function then lifts the interpolation between the coframe values and their Laurent truncations. Unramifiedness over the coframe ring makes the resulting endpoint algebraic, even if its coordinates are algebraically dependent. The original germ and this algebraic arc are homotopic through complex points in the chart. The algebraic local monodromy bound is preserved under this homotopy. Finally, the canonical algebraic fiber isomorphism and homeomorphism of path pairs carry all three operators back to the original family.

There is no assertion of quasi-unipotence for arbitrary loops in the base or for essential singularities. The global nonproper derived direct image need not commute with restriction to a stratum. The theorem about original pairs uses actual singular groups of the fibers and the pair pulled back along each loop.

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

Take a morphism of complex schemes `p : X ⟶ S` and a closed immersion
`f : Y ⟶ X`. Assume that X has finite type and S is locally of finite
type. The constant sheaves are Mathlib's sheafifications of constant
presheaves. The restriction morphism sends each constant to the same
constant on the inverse image. With the standard shift convention,

```
Image.image p f = R p_* Cone(ℂ_X → f_* ℂ_Y)[-1].
```

`scheme` gives an isomorphism to the complex of sheafified relative
singular cochains on the inverse images of opens of S.
`schemeCohomology` takes its cohomology sheaves. These statements
allow nonproper maps and singular, nonreduced and nonseparated schemes.
They need no local product assumption. Compactness of the scheme X in
the formal statement refers to its Zariski topology.

**Construction**

* `basis_scheme` gives a contraction basis adapted to the closed
  subspace by simultaneous semialgebraic triangulation on affine charts.
  The mapping on cohomology induced by each contraction equals the
  identity. The remaining constant cochains are exact in positive
  degrees, and in degree zero they give the kernel of restriction.
* `resolution_quasi` identifies the resulting augmentation as a
  quasi-isomorphism. `restrict_epi` proves local lifting from the
  closed subspace.
* `regular_onto` lifts sections over a regular Lindelöf open to
  actual cochains. It chooses the first shrunk patch containing each
  simplex. Near any point only finitely many earlier patches matter.
  `covered_flasque` extends sections one chart at a time.
* `local_primitive` proves acyclicity of locally zero cochains using
  subdivision and its chain homotopy. `PairMap.Descent.union` passes
  the cochain comparison from affine opens to their unions. This
  avoids assuming the entire analytic space is Hausdorff or that all
  sections there lift to individual cochains.
* `direct_quasi` compares the pushed singular resolution with the
  neighborhood complex. `derived` applies the flasque computation of
  the shifted cone in [`PeriodDerivedImage`](#periodderivedimage).

**Fiberwise comparison**

`localSystem` also assumes local products of the topological pair.
The resulting sheaf is the rule of flat classes on the actual fibers.
Over a smooth base `fromImage` uses an isomorphism
`AnalyticDR.Realizes D (cohomology p f k) d` for a locally free
finite type algebraic connection. `agrees_on_sections`, `evaluation`
and `transport` identify its action on sections and its dual on
cycles, including the endpoint images in relative homology over a path.
The integral lattice and finite generation follow from
[`PeriodRelativeBetti`](#periodrelativebetti).

This comparison does not construct a mixed Hodge module direct image or
a Riemann–Hilbert isomorphism for it. For a subfamily over a stratum,
the derived image here is computed after restricting the family. No
commutation of arbitrary nonproper direct images with restriction to a
closed stratum is asserted.

</details>

<a name="periodrelativebettiscalar"></a>

<details>
<summary>Rational relative singular cohomology · <code>PeriodRelativeBettiScalar</code></summary>

[Lean source](../PeriodRelativeBettiScalar.lean) · [Supporting files](../PeriodRelativeBettiScalar/)

The main theorem is `SharpPeriods.RelativeBetti.Scalar.verified`.
It concerns the actual homology of the dual relative singular chain complex, with rational, integral and complex coefficients. Evaluation against integral cycles determines the comparison map. For every pair with finitely generated integral homology in degree (k), extension of scalars from rational to complex cohomology in that degree is an isomorphism. The integral lattice spans exactly the rational structure. Finite generation in the preceding degree ensures that the kernel of the map from integral cohomology is its torsion subgroup.

The comparison is natural in continuous maps of pairs. `onCo` and `post_generator` give the coefficient maps on individual singular simplices. `post_cls` identifies their action on actual cocycles with the maps defined by evaluation. A chosen rational-linear retraction of the inclusion of the rationals in the complex numbers is used for auxiliary splitting arguments. The comparison from rational to complex cohomology does not depend on that choice.

</details>

<a name="periodrelativebettirational"></a>

<details>
<summary>Rational relative derived images · <code>PeriodRelativeBettiRational</code></summary>

[Lean source](../PeriodRelativeBettiRational.lean) · [Supporting files](../PeriodRelativeBettiRational/)

The main theorem is `SharpPeriods.RelativeBetti.Rational.verified`.
For a complex scheme of finite type, a closed subscheme and a morphism to a locally finite type complex base, it compares the actual relative direct images over the rationals and complex numbers. There is no properness, separatedness, smoothness or local triviality assumption.

`image p i` is the right derived direct image of the shifted cone of restriction from the rational constant sheaf to the ordinary direct image of the rational constant sheaf of the closed subspace. `scheme` identifies this object of Mathlib's bounded below derived category with the sheafified complex of relative singular cochains on inverse images of open neighborhoods. `scalarExtension` is the functor on that derived category induced by the exact scalar extension functor on sheaves. `comparison` identifies the extension of the rational object with the complex derived image, and `compareHigher` compares the cohomology sheaves.

A rational-linear retraction of the inclusion of the rationals in the complex numbers transfers the singular resolution and acyclicity results. The comparison itself comes from changing coefficients on individual singular simplices. The proof that this computes scalar extension after sheafification uses finite integral homology on a basis of neighborhoods. In any affine chart of the base, finite generation holds over every semialgebraic subset of the chart. Mayer–Vietoris over a finite affine cover of the inverse image also treats nonseparated spaces.

The statements compare objects over the original base. They do not assert that restriction of a nonproper derived image to an arbitrary fiber computes the cohomology of that fiber.

</details>

<a name="periodrelativebettiexact"></a>

<details>
<summary>The exact sequence of a scheme pair · <code>PeriodRelativeBettiExact</code></summary>

[Lean source](../PeriodRelativeBettiExact.lean) · [Supporting files](../PeriodRelativeBettiExact/)

[`SharpPeriods.RelativeBetti.LongExact.verified`](../PeriodRelativeBettiExact/Theorem.lean) proves exact comparison for a finite-type complex scheme mapped to a locally finite-type base and marked by a closed subscheme. `triple p i` adds the two absolute terms, modeled by empty markings. The schemes may be singular. A morphism of triples is an actual commutative square of scheme pairs over the base.

* [Sequence.lean](../PeriodRelativeBettiExact/Sequence.lean) constructs the sequence over every commutative coefficient ring. In degree k the terms are the cohomology of the pair, the ambient space and the marking. The third arrow is Mathlib’s connecting homomorphism to relative cohomology in degree k+1. [Change.lean](../PeriodRelativeBettiExact/Change.lean) and [Integer.lean](../PeriodRelativeBettiExact/Integer.lean) compare this map on ordinary complex, rational and integral singular classes, including their evaluations on cycles.
* [Derived.lean](../PeriodRelativeBettiExact/Derived.lean) puts a distinguished triangle on the three actual rational derived direct images. These are the images of the shifted relative constant-sheaf cones, included into the derived category from its bounded-below part. The triangle is obtained by transporting the short exact sequence of neighborhood singular resolutions through the specified comparison isomorphisms. `Triple.computes` and `Triple.connecting` identify its cohomology sequence, **including the sign of the connecting map**, with the sheafified maps from ordinary singular cohomology. [Unital.lean](../PeriodRelativeBettiExact/Unital.lean) proves contravariant functoriality on these triangles. This construction does not identify a separately specified triangle of Saito direct images.
* [System.lean](../PeriodRelativeBettiExact/System.lean) lifts every arrow uniquely to any regular left differential-module realizations of the rational perverse layers on a smooth stable base. The lifts respect the full differential action. [Exact.lean](../PeriodRelativeBettiExact/Exact.lean) proves exactness on every scheme stalk and on sections of every affine open. [NaturalDR.lean](../PeriodRelativeBettiExact/NaturalDR.lean) and [Parallel.lean](../PeriodRelativeBettiExact/Parallel.lean) identify the action of pair maps and the compatibility with transport along paths. The coefficient maps preserve integral classes modulo torsion. Exactness of the integral sequence is asserted on integral cohomology itself.
* [Strata.lean](../PeriodRelativeBettiExact/Strata.lean) constructs one finite frontier partition of a finite-type base by smooth affine strata of pure dimension. It works for all three terms of every pair in a finite family, all degrees and smooth finite-type base changes into each stratum. Each restricted sequence admits the canonical realization. The ordinary rational higher direct image sequence is exact on the original base. The regular differential-module assertions concern direct images of the restricted pairs.
* [Flags.lean](../PeriodRelativeBettiExact/Flags.lean) proves strict exactness on simultaneous Hodge and weight steps on stalks and affine sections when the singular map preserves the supplied rational graded-polarizable mixed flags. No flags are required for the unfiltered statements.

</details>

<a name="periodrelativebettibasechange"></a>

<details>
<summary>Base change for the relative Betti direct image · <code>PeriodRelativeBettiBaseChange</code></summary>

[Lean source](../PeriodRelativeBettiBaseChange.lean) · [Supporting files](../PeriodRelativeBettiBaseChange/)

Let $p:X\to S$ be a morphism of complex schemes and $i:Y\hookrightarrow X$ a closed immersion. The question is whether the periods on a smooth piece of $S$ describe the restriction of the **original** relative direct image. [Theorem.lean](../PeriodRelativeBettiBaseChange/Theorem.lean) proves `SharpPeriods.RelativeBetti.BaseChange.verified : Claims`. Proper maps give an affirmative answer on every piece of a suitable finite stratification. Arbitrary maps give an affirmative answer over a common dense open. A punctured line shows why the distinction matters.

**Which objects and maps are compared?**

Write

$$B_K(p,i)= R p_*\operatorname{Cone}(K_X\to i_*K_Y)[-1]$$

on the spaces of complex points in their ordinary topology. For a scheme morphism $u:T\to S$, let $p_T,i_T$ be the maps of the scheme-theoretic pullback pair. [Derived.lean](../PeriodRelativeBettiBaseChange/Derived.lean) and [Scalar.lean](../PeriodRelativeBettiBaseChange/Scalar.lean) construct the comparison

$$u^{-1}B_K(p,i)\longrightarrow B_K(p_T,i_T)$$

in the bounded below derived category for $K=\mathbb Q,\mathbb C$. [Full.lean](../PeriodRelativeBettiBaseChange/Full.lean) identifies the inverse image here with Mathlib's `mapDerivedCategory` on the original objects in the full derived category. When the comparisons are invertible, the full-category isomorphisms are `baseQ` and `baseC`.

The construction uses pullback of relative singular cochains, the [resolutions of the rational and complex cones](#periodrelativebettirational), and scalar extension. `cohomology` and `cohomologyC` identify the maps on each cohomology sheaf. `specialization` proves that the rational stalk map commutes with restriction to the actual fibers and with their canonical identification. The comparison uses these resolutions throughout. A separate identification with an abstract exchange transformation for arbitrary derived coefficients lies outside this result.

**When does base change hold?**

The standing hypotheses are that $X,T$ have finite type over $\mathbb C$, and $S$ has locally finite type. No smoothness or reducedness of the pair is required.

* `proper_both` applies whenever $p$ is proper as a scheme morphism. The schemes $S,T$ need not be separated. `scheme_good` identifies the original rational stalk with the singular cohomology of the fiber pair. The analytic variant `analytic_computes` assumes a proper map on complex points and Hausdorff spaces of complex points for $X,T$.
* `open_both` applies to every $u$ inducing an open embedding on complex points, including every open immersion. This alone makes no assertion that the original stalk agrees with the cohomology of the fiber.
* `generic_both` gives a common dense Zariski open for any finite collection of pairs. It works simultaneously for every finite-type base change whose complex points land there.
* [Obstruction.lean](../PeriodRelativeBettiBaseChange/Obstruction.lean) proves an exact test. The two derived arrows are invertible under the same condition `Computes`. When the pulled-back pair is [stable](#periodrelativebettilocal), `stable_iff` identifies this condition with invertibility in every degree of specialization from the original rational stalk to the original fiber at every image point.

The proper case uses the scheme valuative criterion. [Proper.lean](../PeriodRelativeBettiBaseChange/Proper.lean) proves that universal closedness gives a proper map of complex point spaces, using the valuation ring of finite elements of an ultrapower of $\mathbb C$. Over affine charts of the base, separatedness gives Hausdorff total space. A simultaneous triangulation produces [neighborhood homotopies](../PeriodRelativeBettiBaseChange/Relative.lean) preserving the marking and the fiber. Closedness makes inverse images of base neighborhoods cofinal among neighborhoods of that fiber. [Close.lean](../PeriodRelativeBettiBaseChange/Close.lean) uses the homotopies to compute specialization.

**What follows for periods?**

Assume also that $S$ has finite type. For any finite family of proper pairs, [`OriginalLES.common`](../PeriodRelativeBettiBaseChange/Consecutive.lean) gives one finite partition of the entire Zariski space into smooth affine immersed strata with the frontier condition. One bound works for all ordinary cohomological degrees of the original relative, ambient and marked direct images over both fields. On each stratum of complex dimension $d$, degree $k+d$ of perverse cohomology of the pulled-back original image is the Betti local system in degree $k$ shifted by $d$. [`OriginalLES.uniform`](../PeriodRelativeBettiBaseChange/Uniform.lean) gives the corresponding result over one dense Zariski open for arbitrary pairs. Its cohomological bound applies after base change into that open. Every smooth finite-type base change there has the comparison for all three terms. Use `LongExact.triple p i` to form the three terms from a pair.

[`OriginalLES.compatible`](../PeriodRelativeBettiBaseChange/Connecting.lean) intertwines all original long exact sequence arrows, including the connecting maps. [`OriginalLES.determines`](../PeriodRelativeBettiBaseChange/Consecutive.lean) identifies the unique differential-module map comparing each shifted arrow after extension of scalars. They form the [sequence exact on all algebraic stalks and affine sections](#periodrelativebettiexact).

On smooth bases with base change and stability, [`Regular.canonical`](../PeriodRelativeBettiBaseChange/Realization.lean) realizes the complexified rational perverse layer by the shifted analytic de Rham complex of a regular algebraic left differential module. `unpack` takes any such comparison as input and `recovers` proves that the resulting derived comparison agrees with the input. `unique` gives the unique differential-module isomorphism respecting the prescribed comparisons. [Evaluation.lean](../PeriodRelativeBettiBaseChange/Evaluation.lean) and [Lattice.lean](../PeriodRelativeBettiBaseChange/Lattice.lean) identify the original stalk, its scalar extension, integral cohomology modulo torsion, evaluation on original cycles and transport along image paths. [`Regular.graphs`](../PeriodRelativeBettiBaseChange/Periods.lean) puts algebraic readings with single-valued scalar continuation along these paths in the [constructed period language](#periodrelativebettirealization).

**Limits of the comparison**

The order of operations is inverse image of the original direct image, then perverse cohomology in the [single-stratum t-structure](#periodrelativebettiperverse). There is no claim that restriction commutes with a global perverse cohomology functor across strata. The regular comparison concerns the underlying differential module and Betti structure. It does not construct mixed Hodge module filtrations or their gluing across the boundary.

For $`\mathbb A^1\setminus\{0\}\hookrightarrow\mathbb A^1`$ with empty marking, the constant class persists on every neighborhood of zero, while the fiber is empty. [`Example.not_full`](../PeriodRelativeBettiBaseChange/Counterexample.lean) and [`Example.not_fullC`](../PeriodRelativeBettiBaseChange/Obstruction.lean) show that the two derived objects at zero admit no isomorphism over either field. Consequently one cannot replace the cone for a restricted nonproper pair by the inverse image of the original cone on arbitrary lower-dimensional strata without checking base change.

</details>

<a name="periodrelativebettiperverse"></a>

<details>
<summary>Perverse cohomology on a smooth stratum · <code>PeriodRelativeBettiPerverse</code></summary>

[Lean source](../PeriodRelativeBettiPerverse.lean) · [Supporting files](../PeriodRelativeBettiPerverse/)

The main theorem is `SharpPeriods.RelativeBetti.Perverse.verified`. For every finite-type complex scheme pair over a finite-type complex base, `strata` constructs a finite partition of the entire Zariski space. Every piece is a smooth affine immersion of pure relative dimension over the complex numbers. The partition satisfies the frontier condition. A single finite smooth affine hypercover and a single bound on the nonzero Betti degrees work on all pieces.

Over each piece of complex dimension $d$, the rational and complex direct images of the restricted pair belong to the bounded derived category with finite locally constant cohomology. In perverse degree $k+d$ they are the respective flat Betti systems in conventional degree $k$, shifted by $d$. Complexification of the rational perverse cohomology gives the complex perverse cohomology. The same comparison works after any finite-type base change into one piece, using the shift selected for the new base. The shift describes middle perversity on a smooth base of that pure dimension.

**The single-stratum category**

A finite local system has at every point a finite-dimensional stalk with linear representatives on a neighborhood whose germs remain a basis. `Frame.sections` and `Frame.restrict` identify its sections on smaller opens with locally constant functions and their restrictions. Exactness at stalks and the five lemma show closure under the cohomological operations in a distinguished triangle. The bounded complexes with this cohomology form a triangulated full subcategory of Mathlib's derived category.

On a single stratum the stratum inclusion is the identity. Thus support and cosupport mean that ordinary cohomology vanishes above or below the degree shifted by the complex dimension. `t` constructs the induced Mathlib t-structure. `Hperv` takes its upper and lower truncations at the specified degree and shifts their slice into the heart. `localFormula` proves the resulting identification as a natural isomorphism of functors.

These theorems compute the direct image **after** restricting the pair. They do not construct a perverse t-structure across a boundary between strata or assert that arbitrary nonproper direct images commute with restriction.

</details>

<a name="periodrelativebetticoefficients"></a>

<details>
<summary>Rational coefficients in the geometric comparison · <code>PeriodRelativeBettiCoefficients</code></summary>

[Lean source](../PeriodRelativeBettiCoefficients.lean) · [Supporting files](../PeriodRelativeBettiCoefficients/)

The closed target is `SharpPeriods.RelativeBetti.Coefficients.verified` in [Theorem.lean](../PeriodRelativeBettiCoefficients/Theorem.lean). It checks that the rational structure of the smooth realization is induced by the original rational relative derived direct image.

1. [Natural.lean](../PeriodRelativeBettiCoefficients/Natural.lean) constructs a natural isomorphism commuting cohomology with complexification on the bounded below derived category of rational sheaves. [Derived.lean](../PeriodRelativeBettiCoefficients/Derived.lean) proves that the cohomology of the original derived comparison is precisely `Rational.compareHigher` after this isomorphism. This calculation needs no stability or smoothness of the base.
2. On a stable restricted family, [Scheme.lean](../PeriodRelativeBettiCoefficients/Scheme.lean) proves `commutes` and `on_rational`. Restriction to the fibers intertwines the coefficient map with inclusion of flat fields that have rational values on integral cycles. [Perverse.lean](../PeriodRelativeBettiCoefficients/Perverse.lean) gives the corresponding equality of isomorphisms for perverse cohomology on the stratum.
3. For any smooth realization with its derived comparison, [Stalk.lean](../PeriodRelativeBettiCoefficients/Stalk.lean) evaluates an arbitrary germ of the rational higher direct image in the solution space. The theorem `agrees` identifies the resulting map `toDR` with the image of every representative under the given Riemann–Hilbert comparison.
4. [Integer.lean](../PeriodRelativeBettiCoefficients/Integer.lean) and [Fiber.lean](../PeriodRelativeBettiCoefficients/Fiber.lean) identify the exact image of the rational stalk and integral relative cohomology. Their images are `MixedComparison.rational` and `MixedComparison.integral`. The integral kernel is torsion, `moduloTorsion` identifies the quotient with the lattice, and `extension` identifies the complexified rational stalk with the algebraic fiber. The integral inclusion factors through the indicated rational stalk map.

Perverse cohomology here uses the t-structure for locally constant cohomology on one smooth stratum. For a general pair the construction on each stratum uses the restricted family. The comparison does not assert base change for a nonproper direct image across the boundary of a stratum.

</details>

<a name="periodrelativebettirealization"></a>

<details>
<summary>Rational Riemann–Hilbert comparison for geometric periods · <code>PeriodRelativeBettiRealization</code></summary>

[Lean source](../PeriodRelativeBettiRealization.lean) · [Supporting files](../PeriodRelativeBettiRealization/)

`SharpPeriods.PerversePeriods.verified : Claims` proves existence, uniqueness, transport, stratification and quantitative sharpness. The direct images are taken after restricting the scheme pair to the given base. The total space and its closed subscheme may be singular.

* `layer P d` takes degree `k+d` in the single-stratum perverse t-structure of [`PeriodRelativeBettiPerverse`](#periodrelativebettiperverse), applied to the rational relative derived direct image. `source P d` extends scalars to ℂ. `bridge` identifies it with the shifted ordinary complex direct-image cohomology sheaf. The construction allows any shift. The period languages and the strata theorem use the complex dimension of the smooth stratum.
* `Realization` consists of a regular left algebraic differential module and an isomorphism from this complexified rational object to its shifted analytic de Rham complex. `coherent` derives the bundle conditions from finite presentation. Regularity tests algebraic curves including points at infinity. `canonical` constructs such a realization using `GeometricGlobal.image`. The pair carries no comparison or regularity hypothesis. On a given stratum it carries the Betti stability property of `GeometricPeriods.Pair`.
* `Realization.compare` gives the unique isomorphism for the full left actions making the given derived comparison square commute. `derived_faithful` detects flat maps by their derived maps. `Realization.corresponds_iff` identifies commutation in the derived category with preservation of all periods in both directions. `Realization.Corresponds.square` gives the equality for the actual induced analytic chain isomorphism. `eval`, `paths` and `transports` use the original relative homology and the pair pulled back to a path.
* `simultaneous` gives one frontier partition by smooth affine strata of pure dimension and one finite degree bound for a finite family of algebraic pairs. Each pair has a common smooth hypercover throughout that partition. Every degree has a rational perverse realization with the stated uniqueness, also after smooth finite-type base changes into a piece. The shift in `Gives` can be set to the dimension of the new base.
* `periods` admits all realizing regular left modules on smooth finite-type strata of pure dimension. `constructed` uses only the canonical module on such affine strata. Each generator is the graph of one complex scalar, with semialgebraic domain and path-independent scalar continuation. `Choice.equivalent` proves that both languages define exactly the same sets as `GeometricScalar.periods`. It partitions the chart of each scalar generator and pulls back the algebraic section and the actual cycles. `estimates` and `unconditional` give `LocalPeriods.LocalClass.Conclusion` for the two languages.

These results construct the regular left module, the rational perverse comparison and the pairing used by the manuscript on smooth strata. For supplied weight and Hodge filtrations with graded polarizations, `Realization.Corresponds.mixed` transports the data through the same unique derived comparison. The construction of Saito’s category, its direct-image functor on filtered objects and the existence of these filtrations on every geometric family are outside this result. The t-structure here is for locally constant cohomology on a single smooth stratum. There is no assertion that the nonproper direct image on the original base commutes with restriction to an arbitrary closed stratum. The estimates use the quantitative input formats of `LocalPeriods`. The construction of a hypercover and a partition from an arbitrary scheme presentation is qualitative.

</details>

## Computing Betti groups by smooth affine resolutions

[Resolution of a pair](#periodrelativebettiresolve) treats the total space and its marking together. Follow the augmentation from the total chain complex to the original chains, then check [transport along paths](#periodrelativebettitravel) on the diagram.

<a name="periodrelativebettiresolve"></a>

<details>
<summary>Smooth affine resolutions of relative singular homology · <code>PeriodRelativeBettiResolve</code></summary>

[Lean source](../PeriodRelativeBettiResolve.lean) · [Supporting files](../PeriodRelativeBettiResolve/)

`SharpPeriods.Hyperdescent.Pair.verified : Claims` applies to any
finite-type complex scheme X and any closed immersion Y → X. At any
prescribed finite height N it constructs two compatible augmented
simplicial resolutions. Every positive term is affine and smooth
over the ground field. The relative diagram computes the relative
singular homology of the pair of complex point spaces in every degree
k with k + 2 ≤ N. Neither reducedness nor separatedness is required.

**What the maps do**

`Pair.shape N` has 2N nodes. An ambient term with j + 1 vertices
belongs to column j. The corresponding term resolving Y belongs to
column j + 1. The latter has the opposite face differential and maps
to the ambient term with coefficient one. `Pair.Ladder.cancellation`
proves cancellation as an identity on individual scheme morphisms.

`Pair.resolution` works for any bounded pair of truncated hypercovers
with the convergent-sequence lifting property and an embedding on
complex points at level zero. Its comparison sends a homogeneous
cycle of degree k to the image of its column-zero k-chain. The
statement `Pair.Resolves` proves that this is a relative cycle, that
the map kills total boundaries, that its kernel consists of total
boundaries, and that it reaches every relative singular class.
`Resolves.classes` works with the existing quotient of diagram
cycles. `Resolves.linear` gives the linear equivalence with the
corresponding quotient module. `Resolves.linear_apply` relates them.

`Base.resolution` gives comparison after algebraic base change between
finite-type schemes. `Frame.classes` and `Frame.linear` work on
individual scheme-theoretic fibers. A frame identifies the coordinate
system on each node and must include every point over the parameters
in use. `Pair.canonical` supplies the identity frame.

**Dependencies and scope**

The [coskeleton proof](#periodrelativebettihyper) supplies
the two absolute comparisons. [`PeriodRelativeBettiCone`](#periodrelativebetticone) handles
mapping cones and the relative singular homology of an embedded pair.
[`PeriodRelativeBettiLadder`](#periodrelativebettiladder) implements the common diagram shape.
Finite truncation preserves cycles and their possible fillings in the
stated range.

The smoothness assertion concerns the resolved terms over ℂ. Their
maps to a parameter space can have singular fibers. This comparison
is on the Betti side and does not itself identify algebraic de Rham
or filtered D-module realizations.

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

* [Separated.lean](../PeriodSmoothCover/Separated.lean) uses jets and Krull intersection
  to pass from vanishing on an analytic neighborhood in étale
  coordinates to an algebraic annihilator nonzero at the center.
* [Face.lean](../PeriodSmoothCover/Face.lean) and [Factor.lean](../PeriodSmoothCover/Factor.lean) treat coordinate
  faces of the charts that monomialize the product of the defining
  equations. After extraction the support of the coordinates is fixed.
* [Charts.lean](../PeriodSmoothCover/Charts.lean) and [Affine.lean](../PeriodSmoothCover/Affine.lean) construct
  finitely many principal opens mapping to the given quotient ring.
* [Source.lean](../PeriodSmoothCover/Source.lean) takes the finite disjoint union.
  [Theorem.lean](../PeriodSmoothCover/Theorem.lean) applies the affine result on open charts
  of X. The [hypercover construction](#periodhypercover)
  applies this result to matching schemes.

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

[Limits.lean](../PeriodHypercover/Limits.lean) represents compatible faces by a finite-type
scheme. [Matching.lean](../PeriodHypercover/Matching.lean) identifies its complex points
homeomorphically. [Filling.lean](../PeriodHypercover/Filling.lean) uses
[smooth affine sources](#periodsmoothcover) and adds the
marked generators to the ambient ones. [Degenerate.lean](../PeriodHypercover/Degenerate.lean)
factors each map missing a vertex through its image. The result is
independent of the injective factorization, which gives the simplicial
identities in [Simplicial.lean](../PeriodHypercover/Simplicial.lean).

[Universal.lean](../PeriodHypercover/Universal.lean) proves that the lifting property
survives every algebraic base change. [Base.lean](../PeriodHypercover/Base.lean) identifies
both augmentations and their map after base change. Smoothness over
the new base is a separate question.

</details>

<a name="perioddiagramcover"></a>

<details>
<summary>Simultaneous smooth affine hypercovers · <code>PeriodDiagramCover</code></summary>

[Lean source](../PeriodDiagramCover.lean) · [Supporting files](../PeriodDiagramCover/)

`SharpPeriods.DiagramCover.verified` proves that every finite graded diagram of affine algebras of finite type over the complex numbers admits compatible smooth affine hypercovers through any finite order. All two-step cancellations lift, including for diagrams with nontrivial complex arrow weights.

* `Network.bound` uses the grading to show that each pair of nodes admits only finitely many distinct composites of diagram arrows.
* `Model` resolves a finite family of schemes and all the selected composites. At each stage the filler for a target includes a disjoint copy of the source filler for each arrow to that target. Composition acts by relabeling copies. The identity copy supplies the required subsequence lifting for the matching space.
* `square_aug`, `square_base` and `face_base` relate the simplicial maps to the original diagram over the parameter scheme.
* `cancel` proves formal cancellation in arbitrary complex coefficient modules. The use of actual composite morphisms makes the construction respect equalities that already hold in the algebraic diagram.

The covers give smooth total spaces over the ground field. This construction does not assume that the parameter maps are smooth.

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

The two augmented hypercovers supply 2N positive terms. Each term is
affine and smooth over ℂ. Taking its global coordinates produces a
K-algebra. The signed cancellation on two-step composites holds
already on the homomorphisms of K-algebras. The comparison is
independent of the choice of presentation of each affine term.

At a character x of K the diagram uses ordinary singular chains on
the actual character fibers, with the usual pointwise topology.
For k + 2 ≤ N, augmentation computes the relative Betti space in
degree k on the scheme-theoretic fiber at x. `Layout.linear` and
`Layout.classes` identify the linear and quotient presentations
of this comparison. Smoothness of the individual fibers over K
is a separate issue.

</details>

<a name="periodrelativebetticomplex"></a>

<details>
<summary>Total singular chains · <code>PeriodRelativeBettiComplex</code></summary>

[Lean source](../PeriodRelativeBettiComplex.lean) · [Supporting files](../PeriodRelativeBettiComplex/)

Work in `SharpPeriods.Hyperdescent`. This group supplies the homological algebra for [Čech descent](#periodrelativebettinerve). Its vertical chains are finite complex linear combinations of ordinary continuous singular simplices. A horizontal differential is an alternating sum of face maps. A homogeneous total chain in degree `k` can use only the columns through `k`.

`QuasiAt` requires surjectivity on cycles up to boundaries and reflection of boundaries in the indicated degree. In [Augment.lean](../PeriodRelativeBettiComplex/Augment.lean), `acyclic_iff` identifies the quasi-isomorphism property of the augmentation with exactness of the augmented total complex. [Comparison.lean](../PeriodRelativeBettiComplex/Comparison.lean) lifts the cycle and boundary equations downwards through the columns. [Double.lean](../PeriodRelativeBettiComplex/Double.lean) uses the two orders of totalization to compare resolutions in two simplicial directions.

</details>

<a name="periodrelativebetticone"></a>

<details>
<summary>Relative singular chains · <code>PeriodRelativeBettiCone</code></summary>

[Lean source](../PeriodRelativeBettiCone.lean) · [Supporting files](../PeriodRelativeBettiCone/)

[Relative.lean](../PeriodRelativeBettiCone/Relative.lean) identifies the homological cone of an embedding with the relative singular chains of the target modulo chains supported on the image, up to quasi-isomorphism. [Square.lean](../PeriodRelativeBettiCone/Square.lean) compares cones under a commutative square. These results use complex coefficients.

The scheme statement is `SharpPeriods.Hyperdescent.Coskeleton.computes` in [Scheme.lean](../PeriodRelativeBettiCone/Scheme.lean). Take a morphism of two bounded truncated scheme hypercovers with the prescribed augmentation square. If the map of the augmented spaces embeds their complex points, projection from the cone on the two coskeleta represents every relative homology class and detects all boundaries. The passage back to finitely many affine terms is in [PeriodRelativeBettiResolve](#periodrelativebettiresolve).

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

* `classes` and `linear` compare the two presentations of diagram homology
  with the same relative Betti space. `linear_apply` proves agreement.
* `image` identifies the actual representative coming from any absolute
  cycle in the character fiber. Its map is `actual`.
* `travels` identifies the two endpoint relations for any continuous path
  of base characters. The proof constructs a homeomorphism over the
  entire interval.
* `overClasses`, `overLinear`, `over_image` and `over_travels` give the
  corresponding results after a scheme base change. The endpoint
  morphisms from Spec ℂ to the new base must be closed immersions.
  This holds on bases locally of finite type over ℂ.

The result compares relations on classes. It makes no assertion of
local triviality or of uniqueness of transport across exceptional fibers.

</details>

<a name="periodrelativebettiladder"></a>

<details>
<summary>The finite diagram of a relative hypercover · <code>PeriodRelativeBettiLadder</code></summary>

[Lean source](../PeriodRelativeBettiLadder.lean) · [Supporting files](../PeriodRelativeBettiLadder/)

In `SharpPeriods.Hyperdescent.Pair`, `shape N` has two columns of `N` terms. They describe the ambient space and the marked space. The arrows are simplicial faces within each column and the morphism from the marked terms to the ambient terms. The signs and the degree shift on the marked side are those of the homological cone.

[Cancel.lean](../PeriodRelativeBettiLadder/Cancel.lean) proves cancellation of weighted composites, and [Sweep.lean](../PeriodRelativeBettiLadder/Sweep.lean) computes each column of the horizontal differential. In [Diagram.lean](../PeriodRelativeBettiLadder/Diagram.lean), `Ladder.scheme` takes the complex points of the given schemes, and `Ladder.scheme_cancel` proves the diagram identity for the resulting continuous maps. [PeriodRelativeBettiResolve](#periodrelativebettiresolve) proves that the resulting diagram computes relative homology in the specified range.

</details>

<a name="periodrelativebettinerve"></a>

<details>
<summary>Singular Čech descent · <code>PeriodRelativeBettiNerve</code></summary>

[Lean source](../PeriodRelativeBettiNerve.lean) · [Supporting files](../PeriodRelativeBettiNerve/)

The Čech nerve of a relation consists of tuples in one fiber. This group proves exactness of its augmented complex of ordinary complex singular chains under local geometric conditions. The main comparison uses a compact refinement and relative neighborhood deformations in the mixed fiber products. A continuous section of the original cover is unnecessary.

[Subdivision.lean](../PeriodRelativeBettiNerve/Subdivision.lean) and [Total.lean](../PeriodRelativeBettiNerve/Total.lean) prove that subdivision and its chain homotopy respect the horizontal maps. [Fiber.lean](../PeriodRelativeBettiNerve/Fiber.lean) reduces local exactness to filling over a fiber and shrinking the neighborhood. [Mixed.lean](../PeriodRelativeBettiNerve/Mixed.lean) proves `SharpPeriods.Hyperdescent.compactNerve` and `localNerve`. [Tame.lean](../PeriodRelativeBettiNerve/Tame.lean) constructs the required deformations for semialgebraic pairs. The scheme application is in [PeriodRelativeBettiSubmersion](#periodrelativebettisubmersion).

</details>

<a name="periodrelativebettisubmersion"></a>

<details>
<summary>Čech descent for morphisms with convergent lifts · <code>PeriodRelativeBettiSubmersion</code></summary>

[Lean source](../PeriodRelativeBettiSubmersion.lean) · [Supporting files](../PeriodRelativeBettiSubmersion/)

The closed target is `SharpPeriods.Hyperdescent.Submersion.verified` in [Morphism.lean](../PeriodRelativeBettiSubmersion/Morphism.lean). For a morphism of finite-type complex schemes, assume every convergent sequence in the target has a subsequence with convergent lifts in the source, including a lift of the specified limit. Then the augmentation of the Čech nerve on complex points induces an isomorphism on complex singular homology in every degree.

[Bounds.lean](../PeriodRelativeBettiSubmersion/Bounds.lean) deduces local compact refinements from the sequence condition. Affine coordinates on the mixed fiber products allow [Graph.lean](../PeriodRelativeBettiSubmersion/Graph.lean) to prove the relative deformation property used by [PeriodRelativeBettiNerve](#periodrelativebettinerve). The hypothesis is topological. There is no differential rank, properness or separatedness hypothesis. [PeriodRelativeBettiHyper](#periodrelativebettihyper) iterates the result over matching maps.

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

The second theorem treats a truncated augmented simplicial scheme.
Input consists of finite type at each level and the same lifting
property for the maps to matching spaces. The theorem gives the
augmentation comparison for the simplicial coskeleton at each
available level, in every degree. Level zero is the scheme being
resolved. Level j for j > 0 has j ordered vertices. The comparison
of mapping cones in [`PeriodRelativeBettiCone`](#periodrelativebetticone) also identifies the
relative homology for a map of such resolutions over an embedding.

**Proof**

- [`PeriodRelativeBettiComplex`](#periodrelativebetticomplex) develops alternating chain maps,
  first-quadrant total complexes and the comparison by rows or columns.
  An element of a fixed total degree has only finitely many relevant
  entries.
- [`PeriodRelativeBettiNerve`](#periodrelativebettinerve) proves a local-to-global filling theorem
  using subdivision and an induction on degree for unions of open sets.
  Closed maps with neighborhood deformations of each fiber admit
  comparison with the fiber diagrams. A second Čech direction allows
  the use of a smaller proper cover.
- [`PeriodRelativeBettiSubmersion`](#periodrelativebettisubmersion) constructs that refinement over a
  target chart. Convergent lifting gives a uniform bound locally on
  the needed affine lifts. Intersecting with the corresponding closed
  ball gives a compact semialgebraic source. A single product of
  coordinate charts contains the whole fiber to be deformed.
  Independent choices of charts for the fixed vertices let the source
  and target be nonseparated.
- `PeriodRelativeBettiHyper` compares adjacent coskeleta. Independent
  next-level matches lift simultaneously after passing to a subsequence.
  Factorization of monotone maps extends injective-face data to all
  degeneracies. The horizontal prism contracts the positive Čech rows
  onto their diagonals. The columns satisfy the preceding scheme
  theorem. This proves the result by induction from the constant
  augmented diagram.

The results concern the Betti complexes. They use no de Rham
comparison, filtration, period cost, or assumptions on the smoothness
of any term. The construction of hypercovers satisfying the hypotheses
is in [`PeriodHypercover`](#periodhypercover).

</details>

<a name="periodrelativebettistack"></a>

<details>
<summary>Betti descent for a finite algebraic diagram · <code>PeriodRelativeBettiStack</code></summary>

[Lean source](../PeriodRelativeBettiStack.lean) · [Supporting files](../PeriodRelativeBettiStack/)

`SharpPeriods.Hyperdescent.Stack.verified : Claims` applies to every weighted diagram of affine algebras of finite type over ℂ, over a common finite-type base algebra. Its formal weighted composites cancel in the sense of `AlgebraicBundleDiagram.Rings`. The input algebras can be singular. The theorem constructs a finite diagram of absolutely smooth affine algebras. For truncation height `N`, one diagram serves every degree `k` with `k+2 ≤ N`.

The original node and the simplicial degree label the nodes of the stack. The degree-zero layer projects to the original diagram. `Ladder.cancellation` gives a formal identity for every test on the actual composite arrows. `Block.Hom.solve` lifts the two boundary equations by descending induction on the height of the original column. `Tower.computes` applies this argument to the singular chains of augmented simplicial spaces. Exactness for the algebraic resolution follows from the matching maps after base change to each complex parameter and the descent theorem of [`PeriodRelativeBettiHyper`](#periodrelativebettihyper).

For any layout, `DiagramStack.Layout.linear` is a linear isomorphism on total Betti classes over **every** base character. `Computes.classOf` computes the isomorphism on a given representative. `Layout.forward` preserves transport along any path. `Layout.strata` gives one frontier partition of the base into pure-dimensional smooth affine strata on which transport is equivalent in both directions. Over a domain, `Layout.generic` supplies a nonempty principal open with the same two-way comparison.

Here transport is equality of endpoint images in total homology over the actual pulled-back path. The proof needs no choices of paths to specify the class isomorphism. Absolute smoothness of the new terms is over ℂ. Smoothness over the parameter algebra, interpretation of de Rham cocycles and estimates on the sizes of the new diagrams are separate questions.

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

* `Frame.forward` maps equality of diagram endpoint classes to
  equality of the ordinary relative endpoint classes along any path.
* `Frame.family` proves that the augmented total diagram computes
  ordinary relative homology over any contractible metric parameter
  space mapping continuously into a single piece. The proof uses
  homology equivalences for insertions into each node, including
  integral descent on overlaps. It needs no continuous section of
  a matching map.
* `Frame.travels` proves the endpoint equivalence in each piece.
  `Layout.generic` gives one principal open on an affine integral
  base. Its denominator is independent of k.
* `SharpPeriods.AlgebraicBundleBase.Morphism.Cartesian.travels`
  identifies transport along arbitrary paths under Cartesian maps
  of affine ring diagrams, including iterated localizations.

This comparison concerns the topology of relative singular homology.
It does not assume a period identity or a de Rham comparison.

</details>

<a name="perioddiagramstack"></a>

<details>
<summary>Relative class and period on a simultaneous hypercover · <code>PeriodDiagramStack</code></summary>

[Lean source](../PeriodDiagramStack.lean) · [Supporting files](../PeriodDiagramStack/)

`SharpPeriods.DiagramStack.verified` compares the period of any relative algebraic class in a finite diagram with that of its pullback to a diagram of smooth affine schemes. The absolute coordinate algebras are of finite type over the complex numbers. The initial diagram can have singular terms.

* `DiagramCover.resolve` supplies compatible truncated covers in every finite degree. The stack combines the old arrows with signed simplicial faces.
* `Layout.augmented` proves a weighted identity for every test function on the augmented algebra maps. `Layout.cohomology` uses it to lift the original class to the bottom simplicial row, preserving the total differential and degree.
* `agrees` is equality of both pairings on **all** fibers in degree `k` whenever the truncation reaches `k+2`. It uses ordinary singular cohomology, tame representatives, and algebraic pullback on every simplex.
* [The homology and transport comparison](#periodrelativebettistack) holds over each piece of one finite algebraic partition. Over an integral base, `origin` extracts a nonempty principal open and the comparison used in the extension of sections.

The pairing does not depend on which tame representative is chosen. The generic transport statement places no smoothness requirement on the original family.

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

* `Basic` gives the coboundary, restrictions and pullbacks.
* `Dual` uses extension of linear functionals to deduce cohomology comparison from chains representing all ordinary cycles and detecting their boundaries.
* `Comparison` uses the semialgebraic homology theorem in `PeriodStokes.Homology`. Every compact subset of a relatively open piece in a semialgebraic set fits inside a semialgebraic subset of that piece. This suffices for each finite chain and witness of bounding.
* `Homotopy` uses ordinary singular homology to construct a homotopy-invariant cohomology pullback, natural for restrictions. `Theorem` identifies this pullback with the cochain map when a map between subspaces preserves tame simplices.
* `Gluing` and `Mayer` identify the complex on the union with the relative cone of the difference on the intersection, up to cohomology isomorphism. Subdivision and its homotopy stay inside the tame family.
* `Product` gives cochain isomorphisms for disjoint open covers, including arbitrary index sets.

A continuous homotopy equivalence gives an isomorphism on cohomology. A direct pullback on tame cochains requires preservation of tame simplices. `Cochains.verified` gathers the comparison, naturality, and gluing results.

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

* [Forms](../PeriodAnalyticComparison/Forms.lean) and [Complex](../PeriodAnalyticComparison/Complex.lean) construct the cochain map for any flat algebraic morphism. On each probe the map contracts the original form with the pulled-back horizontal dual. It commutes with exterior differentiation and with the degree-zero inclusion of horizontal sections. [Isomorphism](../PeriodAnalyticComparison/Isomorphism.lean) proves invertibility on cochains when both directions are flat.
* [Homology](../PeriodAnalyticComparison/Homology.lean) and [Faithful](../PeriodAnalyticComparison/Faithful.lean) show how the comparison can be tested on degree-zero cohomology. Faithfulness here uses that the objects are isomorphic to sheaves placed in one degree.
* [Derived](../PeriodAnalyticComparison/Derived.lean) compares the original derived maps. [Rational](../PeriodAnalyticComparison/Rational.lean) uses the actual complexification of the rational higher direct image. [Recovery](../PeriodAnalyticComparison/Recovery.lean) proves that commutativity in the derived category is equivalent to agreement on the given period pairings.

`regular` gives the unique compatible algebraic isomorphism when one realization satisfies the rational curve test and the other is regular singular. `compatible` applies directly to an available algebraic comparison. These are statements on smooth strata with the specified comparison maps and stable Betti system.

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

* `affine` gives an ordinary smooth presentation of a principal
  localization. Adjoining one variable for the reciprocal gives
  one new equation. The determinant is multiplied by the
  inverted element, and the old relations together with the new
  equation generate the full kernel.
* `openFamily` constructs the affine rings on the complement
  by inverting the product of marked parameters. `open_map`
  identifies each extended pullback. `Open` also accepts an
  isomorphic choice of localizations.
* `descend` and `Chart.reduce` remove poles of any finite
  order. Contraction with the logarithmic coordinate field and
  division by the pole order give a correction by an exact form.
  The proof applies whenever the differential of the input has
  logarithmic coefficients.
* `Natural.Local.reduce` passes through the columns of the
  finite incidence diagram. `Natural.Scalar.bijective` and
  `Natural.Horizontal.rule` give the comparison on cohomology
  and its compatibility with the connecting map.
* `Open.deRham` and `Open.deRham_rule` identify the logarithmic
  connecting module with the ordinary algebraic de Rham module
  on the open. `projective` proves geometric origin there.
  `open_graph` gives analytic-language graphs on unrestricted
  semialgebraic cuts of the base for independent systems of
  algebraic classes on this open.

The input supplies the normal crossings presentation. The results
do not construct such compactifications for arbitrary varieties or
compare all singular pairs with smooth diagrams.

</details>

<a name="periodsmoothbase"></a>

<details>
<summary>Variation on actual complex scheme fibers · <code>PeriodSmoothBase</code></summary>

[Lean source](../PeriodSmoothBase.lean) · [Supporting files](../PeriodSmoothBase/)

Import `PeriodSmoothBase`. The main namespace is
`SharpPeriods.Variation.Concrete`.

For a separated family of finite type over a finite-type
affine complex base, with a relatively closed subscheme,
take any affine intersection diagram and layout as in
[`PeriodSchemePeriods`](periods.md#periodschemeperiods). No smoothness of the total
space or of the relative subscheme is required.

* `local_chart` finds coordinates inside every neighborhood
  of a smooth base point. `Neighborhood.index` is a
  homeomorphism from an open neighborhood in the actual
  base to an open set in complex coordinate space.
  `Neighborhood.regular` identifies the velocity of every
  algebraic vector field by differentiation of regular functions.
* `computes` gives the same derivative law for the integral
  of each intrinsic class in a finitely generated submodule
  stable under the connection, along any parallel Betti section.
  `computes_all` applies when cohomology is a finite module.
* For a cohomology basis, `operator` is the localized
  Gauss–Manin matrix. `connection` proves holomorphic
  flatness. `fundamental` gives a single fundamental matrix
  that recovers the values on every parallel Betti section.
* In a continuous product trivialization of the pair,
  `branch` gives the unique holomorphic solution with the
  basis values at an initial cycle. For every transported
  endpoint, the resulting functional equals the actual
  period on **every cohomology class**. `all_initial`
  works simultaneously for all initial cycles.
  `verified` combines these conclusions.

**Construction**

Choose a principal open standard smooth at the base
point. A submersive algebra presentation gives an
exact Kähler basis. The algebraic derivations dual to
these differentials recover the complex derivatives.
Adjoining the parameter equations to the defining
relations gives a square system. An ambient vector
annihilating its Jacobian descends to a derivation
on the base ring annihilating the whole coframe, so
it is zero. The analytic inverse function theorem
now supplies an inverse on a small polydisc. Its
image, cut out by polynomial inequalities on the
ambient coordinates, is semialgebraic.

The periods and the Betti transport are preserved
under the canonical identification of the fibers
after localization. Every localized vector field
lifts up to an invertible denominator. Consequently
a finite stable module of original classes yields
one of pulled classes. The proof derives zero
curvature of the localized basis matrix from the
original Lie bracket identity and proves independence
of denominator choices. It does not assume that
cohomology commutes with localization or that the
pulled classes remain a basis.

**Scope**

Finiteness or a finite stable submodule is an input.
The transport assertions use either a parallel Betti
section or a continuous local product of the pair.
The comparison does not assert perfectness of the
pairing or a mixed Hodge module identification.

</details>

## Integration on a smooth affine scheme

[Smooth affine de Rham comparison](#periodalgebraicbundlecompare) is the goal. The local arguments include integration on coordinate sheets and comparison across a coordinate fiber by the [Thom isomorphism](#periodalgebraicbundlethom).

<a name="periodalgebraicbundlecompare"></a>

<details>
<summary>Smooth affine algebraic de Rham comparison · <code>PeriodAlgebraicBundleCompare</code></summary>

[Lean source](../PeriodAlgebraicBundleCompare.lean) · [Supporting files](../PeriodAlgebraicBundleCompare/)

The closed theorem `SharpPeriods.AlgebraicBundleCompare.verified : Claims` gives a natural complex-linear isomorphism from the cohomology of the Kähler differential complex to ordinary complex singular cohomology for every smooth complex algebra in Mathlib's sense. The comparison map restricts in any finite presentation to integration of algebraic forms on semialgebraic singular simplices. It commutes with pullback along every algebra homomorphism. Smoothness includes finite presentation. The spaces of complex points carry the topology of pointwise evaluation. In the complexes, the cochains of all nonnegative degrees are grouped into a product with a square-zero differential. Integration and restriction preserve degree.

`Sheet` proves comparison by induction on the number of coordinates of an affine sheet. It uses the arithmetic, line-comparison, fibration and residue calculations in [`PeriodAlgebraicBundleSlice`](#periodalgebraicbundleslice) and [`PeriodAlgebraicBundleThom`](#periodalgebraicbundlethom). `Affine` constructs integration directly on the Kähler complex, proves Stokes and naturality, and invokes binary principal-open Mayer–Vietoris descent from [`PeriodSmoothDescent`](#periodsmoothdescent). It transfers the resulting isomorphism to all continuous singular simplices using [`PeriodCochains`](#periodcochains).

The map itself is defined for arbitrary finite presentations, including singular rings. Its bijectivity in this theorem requires smoothness. No comparison isomorphism, monodromy condition, compatible system of primitives or regularity hypothesis is supplied as input.

</details>

<a name="periodalgebraicbundleforms"></a>

<details>
<summary>Algebraic de Rham finiteness · <code>PeriodAlgebraicBundleForms</code></summary>

[Lean source](../PeriodAlgebraicBundleForms.lean) · [Supporting files](../PeriodAlgebraicBundleForms/)

`SharpPeriods.AlgebraicBundleForms.verified` proves the closed proposition
`SharpPeriods.AlgebraicBundleForms.Claims`. The ground field is arbitrary of
characteristic zero.

* `Alternating` splits an alternating array on a finite set of directions
  into the arrays with and without one distinguished direction.
* `Affine` computes the Kähler differential on a finite coframe of exact
  differentials. The splitting intertwines the total differential with an
  iterated sequence of cones of directional differentiation. The
  [`PeriodAlgebraicBundleGrowth`](#periodalgebraicbundlegrowth) and [`PeriodAlgebraicBundlePush`](#periodalgebraicbundlepush) results
  give finite-dimensional cohomology in the last, zero-dimensional base.
* `Diagram` filters the total complex of a finite diagram by node level.
  Subtracting lifted representatives and correcting by boundaries reduces
  successively to higher levels. The theorem `Diagram.finite` needs
  square-zero and exact differential coframes on each affine ring.
* The root derives finite type from the polynomial presentations of a
  `Spread.Family`. For ordinary forms, `ordinary` gives finite-dimensional
  cohomology of the canonical total complex. `reduction` supplies a finite
  basis, representatives and the reduction identities for its Gauss–Manin
  matrix.

These results do not require properness or a supplied basis. They leave the
analytic comparison and regularity of a geometric connection to separate
arguments.

</details>

<a name="periodsmoothdescent"></a>

<details>
<summary>Smooth affine comparison from coordinate sheets · <code>PeriodSmoothDescent</code></summary>

[Lean source](../PeriodSmoothDescent.lean) · [Supporting files](../PeriodSmoothDescent/)

`SharpPeriods.SmoothDescent.verified` reduces complex smooth affine comparison to a natural comparison on individual coordinate sheets. Its first conclusion produces a finite principal cover of every smooth affine algebra over a field. Each cover generator, and every multiple of it, gives a localization admitting a sheet.

- `Forms` defines the total Kähler complex, functorial pullback, and an isomorphism with the alternating complex of a coframe.
- `Sheets` constructs the principal cover from standard smooth local presentations.
- `Mayer` proves the algebraic Mayer–Vietoris theorem on principal opens by localization of forms and exactness.
- `Affine` combines the algebraic and topological Mayer–Vietoris squares. The elements for which comparison holds on all smaller principal opens form an ideal. This ideal contains the generators of the cover.
- `Points` identifies complex points of the localized algebras with the corresponding principal opens, including their tame cochains.
- `Theorem` allows any affine presentations of the localizations. A `Calculation` gives a natural map from algebraic forms to tame cochains. `Calculation.smooth` proves it induces a cohomology isomorphism on every smooth affine algebra once it does on sheets. The construction and verification of a particular integration map are separate inputs.

</details>

<a name="periodalgebraicbundlesheet"></a>

<details>
<summary>Complex points and analytic scalar functions · <code>PeriodAlgebraicBundleSheet</code></summary>

[Lean source](../PeriodAlgebraicBundleSheet.lean) · [Supporting files](../PeriodAlgebraicBundleSheet/)

The closed statement is `SharpPeriods.AlgebraicBundleSheet.Claims`, proved by `verified`.

The coordinate functions of a sheet give a local homeomorphism from the complex points with their usual topology to complex coordinate space. `inverse` proves existence of a local inverse along which every algebra element evaluates analytically. Its proof inverts the full square polynomial Jacobian, sets the equation coordinates equal to zero, and uses the solution property to recover ring homomorphisms.

For any open subset of the points, `region` and `Domain.Scalar` define the algebra of functions locally holomorphic in the coordinates. Its partial derivatives do not depend on the local representatives, commute, and extend the original algebraic differential frame by `derivative`.

`frame` uses any chosen finite polynomial presentation for real semialgebraic coordinates. `preserves` and `pull` give cochain maps for affine morphisms. `center_bijective` and `puncture_bijective` identify the cohomology on the two loci with the tame cohomology of complex points of the quotient and localization algebras. `tube` applies the tubular neighborhood theorem to the actual coordinate projection.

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
  normal derivatives to algebraic densities. Differentiation on the left
  and multiplication on the right of the operator algebra commute. The
  resulting ordered polynomial acts on the inverse Jacobian. The change
  of volume element implies that the map kills tangent derivatives.
* `Coordinates` constructs both coframes on the open set where the
  polynomial Jacobian is invertible. `Etale.clear_residue` supplies a
  representative of every polynomial in the raw variables.
* `Sheet` identifies the position and differentiation operators retained
  after projection and restriction to the equations of the chart.
  `Coefficient.equation` uses separability to impose a nonsingular
  polynomial equation on each algebraic base coefficient.
* `Expansion` combines the equations of the base field generators and
  the family. Its Jacobian is block triangular with invertible diagonal
  blocks. Including a field basis among the variables guarantees that
  any function on the original affine node is represented after clearing
  a denominator in the base alone.

The theorem `ordinary` applies to each `Spread.Smooth` with an empty
logarithmic set. It allows a finite separable extension of the field
generated by the polynomial base coordinates. The resulting
`Chart.functional` identifies actual actions on functions, as required
for the subsequent de Rham comparison.

</details>

<a name="periodalgebraicbundlestokes"></a>

<details>
<summary>Integration on smooth affine sheets · <code>PeriodAlgebraicBundleStokes</code></summary>

[Lean source](../PeriodAlgebraicBundleStokes.lean) · [Supporting files](../PeriodAlgebraicBundleStokes/)

The closed statement is `SharpPeriods.AlgebraicBundleStokes.Claims`, proved by `verified`.

`integrate` maps the algebraic exterior complex of a sheet to tame singular cochains of its complex points in any finite polynomial embedding. The map is defined on every subset. `Analytic.integrate` integrates forms with locally holomorphic coefficients on open subsets, and `analytic_eq` compares the two constructions.

`Integral.exists_field` constructs an ambient representative of each Kähler form for any reading of a commutative algebra by locally smooth functions on a real locus. It agrees with Kähler evaluation and exterior differentiation on analytic probes. `Integral.read_d` applies the tame simplex Stokes theorem to this representative. `Directions.sample` proves that the probe evaluations can be computed on coordinate arrays by the determinant formula. `Analytic.sampled` derives this formula for holomorphic coefficients by the chain rule.

`Model.compare` and `Model.center` give cochain identities under change of coordinates and restriction to a fiber. `square` is the commuting square for a morphism preserving the differential frame. `joined_iff` allows the comparison to be tested on a pair of vertical and transverse components.

This group constructs the integration map and proves its functoriality. It does not alone assert that it induces an isomorphism.

</details>

<a name="perioddiscrete"></a>

<details>
<summary>Comparison in dimension zero · <code>PeriodDiscrete</code></summary>

[Lean source](../PeriodDiscrete.lean) · [Supporting files](../PeriodDiscrete/)

`Discrete.evaluation` identifies the coordinate ring of an affine sheet with empty differential frame with all complex-valued functions on its finite set of points. The Kähler differential module vanishes, so the algebra is étale over the algebraically closed ground field.

Every continuous simplex in this finite discrete space is constant. `Discrete.exact` uses the alternating face signs to characterize zero cohomology classes by their degree-zero values. `Discrete.comparison` then proves that any cochain map with the stipulated evaluation of zero-forms is an isomorphism on cohomology. The closed statement is `Discrete.verified`.

</details>

<a name="periodtube"></a>

<details>
<summary>Tubes over complex local coordinates · <code>PeriodTube</code></summary>

[Lean source](../PeriodTube.lean) · [Supporting files](../PeriodTube/)

`Tube.construct` gives an open tube over the zero fiber of the first coordinate of any local homeomorphism from a metric space to a product of the complex line with a topological space. Each normal disc has a positive radius depending continuously on the point of the fiber. The tube map preserves the remaining coordinates.

* `Sheet` constructs local inverse sheets. Agreement on connected radial discs gives both compatibility and injectivity.
* `Neighborhood` glues the sheets and chooses a continuous minorant for the available radii. Rescaling identifies the tube with the unit disc times the fiber.
* `Contraction` gives the homotopy equivalence by projection to the fiber, on the tube and on radial sectors with a star-convex cross section.
* `Theorem` supplies the two slits covering the punctured tube and the disjoint upper and lower half-discs covering their overlap.

The chosen radius need only be continuous. The topological result imposes no properness requirement on the local homeomorphism. `Tube.verified` gathers the conclusions.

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

* `Cone` calculates the relative cohomology from two local primitives and their jump. It proves that primitives with the required equations exist for every relative cocycle.
* `Retraction` supplies the diagonal maps on the slit and half-disc sectors from the same retraction. It identifies the cohomology of the two components of the overlap with a product of two copies of the fiber cohomology.
* `Theorem` applies excision to the tube and the complement. `Context.thom` identifies total fiber cohomology with total relative cohomology. `Context.compute` specifies this isomorphism on any choice of local primitives. `Context.read_tube` reduces the calculation to ordinary restriction when both sector classes come from the tube.

The jump uses the primitive on the disc cut along the positive real ray minus the primitive on the disc cut along the negative real ray. The class above the real axis contributes positively and the class below negatively. The statement concerns total cohomology with complex coefficients and uses no analytic normalization factor.

</details>

<a name="periodalgebraicbundlelog"></a>

<details>
<summary>Residues in the cohomology of affine sheets · <code>PeriodAlgebraicBundleLog</code></summary>

[Lean source](../PeriodAlgebraicBundleLog.lean) · [Supporting files](../PeriodAlgebraicBundleLog/)

`SharpPeriods.AlgebraicBundleLog.verified` proves the closed statement `Claims`. The result uses all exterior degrees together.

A `Puncture X Y a` is a change of sheet realizing localization at the first coordinate minus the scalar a. `openAt` is the canonical example. A relative cocycle in the cone of restriction consists of a closed form on X and a primitive of its restriction to Y. In coordinates a logarithmic primitive has vanishing first component and second component c divided by the translated coordinate. Its residue is c restricted to the fiber.

`Puncture.normalize` reduces arbitrary pole orders by subtracting a differential. It requires only that the second component of the differential has at most a simple pole. `Puncture.every` and `Puncture.all` produce logarithmic representatives on both sides. `Puncture.exact` and `Puncture.detects` identify exactness on either side. `Puncture.iso` gives the resulting linear Gysin isomorphism between fiber cohomology and relative cohomology of the localization map. `match_gysin` fixes the convention for representatives.

`Factor.polynomial` proves that properties invariant under isomorphisms and preserved on filling a single fiber can be extended across the zero set of any nonzero univariate polynomial over an algebraically closed field. This uses actual principal localizations and preserves the differential frame.

This group proves algebraic statements. It leaves identification with the topological Thom map and its normalization under integration to the comparison argument.

</details>

<a name="periodalgebraicbundlethom"></a>

<details>
<summary>Integration across a coordinate fiber · <code>PeriodAlgebraicBundleThom</code></summary>

[Lean source](../PeriodAlgebraicBundleThom.lean) · [Supporting files](../PeriodAlgebraicBundleThom/)

`SharpPeriods.AlgebraicBundleThom.verified` proves the closed proposition `Claims`. For an arbitrary regular coordinate fiber of a smooth affine sheet, the relative integration map identifies the algebraic logarithmic residue with the topological Thom isomorphism up to the scalar −2πi. The sign here comes from subtracting the upper and lower jumps of the chosen logarithms. Consequently comparison on the fiber and its complement implies comparison on the sheet.

`Division` constructs the analytic retraction to the fiber, proves the exact derivative identities, and divides the difference from the retraction by the transverse coordinate. `Slit` constructs a regular correction and integrates logarithms on the slit sectors. `Theorem` reads the jump through the tube Mayer–Vietoris sequence and compares both relative cones. The choice of tube does not affect the stated residue identity.

</details>

<a name="periodalgebraicbundleslice"></a>

<details>
<summary>Comparison away from finitely many fibers · <code>PeriodAlgebraicBundleSlice</code></summary>

[Lean source](../PeriodAlgebraicBundleSlice.lean) · [Supporting files](../PeriodAlgebraicBundleSlice/)

The checked entry point `SharpPeriods.AlgebraicBundleSlice.verified` proves `Claims`. Write a smooth affine sheet as a family over the complex line using one of its coordinates. After inverting a nonzero polynomial in that coordinate, the inclusion of each fiber over any contractible open part of the punctured line induces an isomorphism on cohomology. If integration computes the cohomology of the individual fibers, then it computes the absolute cohomology of this localized sheet.

`Representatives` constructs corrected analytic primitives from the algebraic Gauss–Manin equations. Stokes' formula makes their derivatives explicit and identifies restrictions to fibers with the integral of the given algebraic row. `Punctured` integrates on two contractible cut regions. A global cochain primitive forces their solutions to agree, by comparison on fibers and rational descent. Conversely, the one-variable period theorem realizes all jumps on the components of the overlap. Mayer–Vietoris and the algebraic projection sequence prove bijectivity. The arithmetic estimate, the topological control and the algebraic cohomology basis are all derived from the sheet.

</details>

## Completed forms and independence of coordinates

[Completion](#periodderham) allows a closed scheme to be presented inside a smooth ambient space. For a pair, check how the complex and its pairing behave under a change of embedding, a [refinement of the cover](#periodrefinement) and a change of base.

<a name="periodderham"></a>

<details>
<summary>Algebraic differential forms and their completions · <code>PeriodDeRham</code></summary>

[Lean source](../PeriodDeRham.lean) · [Supporting files](../PeriodDeRham/)

Import `PeriodDeRham`. All declarations are in
`SharpPeriods.DeRham`. The algebraic results hold over arbitrary
commutative rings.

* `exterior K A n` identifies `Omega K A n` with the nth exterior
  power of Mathlib's Kähler differentials of A over K.
  `exterior_symbol` computes the image of a wedge of differentials.
* `d_term`, `leibniz` and `d_squared` characterize exterior
  differentiation. `pull_d` proves naturality.
* `completedExterior` identifies the completion of this model with
  the adic completion of the same exterior power.
* `d_lift` computes the completed differential modulo the rth power
  of the ideal from any representative modulo the next power.
  `pull_lift` computes a pullback without losing an order.
  `differentiate_squared` and `commute` give the complex identity
  and naturality after completion.
* `verified` assembles the principal results.

**Construction**

In `Pullback`, degree n is the quotient of the free A-module on
n-tuples by alternation and the derivation identities in each
position. The symbol of a tuple denotes the wedge of the
differentials of its entries. Differentiation of a term puts its
coefficient at the front of the tuple.

In `Exterior`, insertion of the differential of a ring element
factors through the universal derivation. Iterated insertion of
Kähler differentials gives an alternating map. Its factorization
through the exterior power inverts the map on symbols. This
argument also works over rings of positive characteristic.

`Completion` extends any additive operator that loses a bounded
number of ideal powers. Exterior differentiation loses at most
one by the Leibniz rule. The proof uses finite representatives
of the compatible reductions in `AdicCompletion`. The ideal
need not be finitely generated.

</details>

<a name="periodformalpair"></a>

<details>
<summary>Relative Gauss–Manin cohomology · <code>PeriodFormalPair</code></summary>

[Lean source](../PeriodFormalPair.lean) · [Supporting files](../PeriodFormalPair/)

Import `PeriodFormalPair` for `SharpPeriods.FormalPair.verified`.
The cohomology is that of an arbitrary finite algebraic covering
over a field containing the complex numbers. The input may have
singular chart rings and arbitrary compatible ideals.

* `absolute A` uses the original ordinary charts and removes
  each relative chart by completing at the unit ideal.
  `closedPart A` is the absolute diagram of the closed part.
  `repeatPart A` has the same closed charts on both levels.
* `acyclic` proves vanishing on the repeated diagram using the
  unit coefficient of the cone arrow. A Cartesian square on
  completed forms then gives a long exact sequence.
* `exact_sequence`, `injective` and `horizontal` pass this
  sequence to the intrinsic polynomial presentations. The
  connecting map commutes with every derivation of the base.
  `natural` and `bijective` give naturality and the five-lemma
  comparison for morphisms of pairs.
* `origin` proves geometric origin in degree k from the ambient
  module in degree k and the closed part in degree k−1.
  `degree_zero` only needs the ambient module in degree zero.
* `Single.Presentation` refers to quotient presentations on the
  ordinary charts only. `Single.projective` and
  `Single.complementary` allow independent geometric presentations
  of the two absolute parts. `unrestricted` and `complementary`
  give analytic-language graph definability on semialgebraic cuts.

The sequence itself requires no smoothness. The geometric conclusion
requires geometric origin of the two absolute modules, for instance
from the indicated projective presentations.

</details>

<a name="periodformalsmooth"></a>

<details>
<summary>Comparison of smooth embeddings · <code>PeriodFormalSmooth</code></summary>

[Lean source](../PeriodFormalSmooth.lean) · [Supporting files](../PeriodFormalSmooth/)

Import `PeriodFormalSmooth`. The main namespace is
`SharpPeriods.FormalSmooth`.

* `poincare` is the relative formal Poincaré lemma for a surjection
  from a polynomial algebra to a formally smooth algebra. Complete
  the relative forms at an arbitrary ideal in the target and its
  inverse image in the source. Restriction is then surjective in
  every degree with acyclic kernel.
* `Columns.bijective` passes such a comparison on the columns to
  an isomorphism on total cohomology.
* `restrict` compares the polynomial diagram with the smooth
  ambient diagram. `identify` allows the target to be a
  diagram of singular coordinate algebras.
* `SharpPeriods.AlgebraicPairs.Covering.singularComparison` gives
  the canonical cohomology equivalence using the quotient rings.
  `Covering.Atlas.singular_period` proves that it preserves
  every ordinary relative period.
* `verified` collects the local lemma, the total comparison and
  the intrinsic graph theorem.

**Proof**

Formal smoothness gives a section modulo the square of the
kernel of the surjection. Lift the resulting substitution to
the polynomial ring. It preserves the quotient and sends the
kernel into its square. After r iterations the image of the
kernel lies in its (r+1)st power.

Differentiation loses at most one order. The iterated pullback
modulo order r therefore factors through forms on the quotient.
On the kernel of restriction the rth iterate vanishes to order r.

Interpolate between the substitution and the identity. The
integrated contraction takes values in the kernel because its
projection comes from a constant homotopy. On each closed form,
the sum of the contractions over successive iterates stabilizes
at every order and gives a primitive in the kernel. In degree
zero the closed kernel is trivial.

Remove successive columns from the bottom of the total complex.
The correction remains in the kernel and has the required total
degree. The local sections need not commute with restrictions.

The comparison concerns algebraic completed complexes on a fixed
cover. Integration into the dual of Betti homology is a separate
construction.

</details>

<a name="periodhomotopy"></a>

<details>
<summary>Independence of polynomial embeddings · <code>PeriodHomotopy</code></summary>

[Lean source](../PeriodHomotopy.lean) · [Supporting files](../PeriodHomotopy/)

Import `PeriodHomotopy`. The principal results are in
`SharpPeriods.Homotopy` and `SharpPeriods.Embeddings.Generators`.

* `Motion.homotopy` gives the homotopy identity on the adic
  completions for moving algebra homomorphisms preserving the
  ideals. `Square.completion` proves its naturality.
* `Flow.homotopy` gives the identity on the total Čech complex.
  `agree` shows that two substitutions from a compatible
  polynomial diagram which agree modulo the target ideals have
  identical actions on cohomology.
* `Generators.equivalence` applies to surjections of the original
  rings with exact inverse images of the ideals.
  `Generators.canonical`, `canonical_self` and `canonical_comp`
  identify all choices of polynomial embeddings coherently.
* `Cohomology`, `functor`, `pairing` and `bounded` apply directly
  to a diagram of finite-type algebras. `natural` and `independent`
  identify the ordinary period pairings under morphisms and changes
  of generators. `verified` collects the principal assertions.

**Proof**

The module of differential forms has no norm in this argument.
`Curve` and `Track` describe sums of scalar functions times fixed
vectors. Testing against the algebraic dual suffices for the
fundamental theorem of calculus and preserves membership in a
submodule.

Contraction along a varying algebra map respects the defining
relations of the exterior algebra. Cartan's formula identifies
the derivative of pullback with the sum of the two compositions
of contraction with exterior differentiation. Integration gives
the difference of the endpoint maps. Contraction and its integral
preserve every ideal power, so the identity extends to compatible
adic reductions. A sign on each column cancels the two horizontal
terms in the total complex.

This proves independence among the compatible polynomial diagrams.
It does not require an isomorphism with Betti homology.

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

[Cofinal](../PeriodThickening/Cofinal.lean) constructs the inverse on completed
forms by reading a sufficiently high finite order. Given a
surjection on coordinate rings that respects the two ideals,
[Comparison](../PeriodThickening/Comparison.lean) chooses common polynomial variables
and checks exactness on every column. The hypothesis
`Thick` only requires containment of a power of the pulled-back
ideal in the original ideal. The power can vary from chart to chart.
Over a Noetherian ring it suffices that the pulled-back ideal lie
in the original radical.

[Reduction](../PeriodThickening/Reduction.lean) proves the horizontal isomorphism
on intrinsic cohomology, the homeomorphisms on complex points
and the equality of the actual ordinary period pairings after
changing the atlas. [Origin](../PeriodThickening/Origin.lean) proves that mixed
geometric origin is equivalent for the two connections and
in particular for a diagram and its reduction. This last
statement uses a field of parameters with a differential
coordinate system.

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

* `Completion.square` proves exactness for any finite module
  over a Noetherian ring. Artin–Rees compares the two ideal
  filtrations on the left. Sums of compatible increments give
  surjectivity onto the completed intersection.
* `Support.mayer_vietoris` gives the three kernel–image
  equalities in the long exact sequence of intrinsic completed
  cohomology. `Support.injective` gives its initial injection.
  `Support.canonical_map` identifies the restriction maps.
* `Square.Morphism.natural` and `Support.horizontal` give
  naturality and commutation of the connecting map with every
  derivation of the base field over the complex numbers.
* `Support.origin`, `Support.origin_parts` and
  `Support.origin_inter` pass geometric origin through each
  position of the sequence. `Support.degree_zero` requires no
  intersection hypothesis.

No transversality or reducedness is required. The geometric-origin
statements use the specified origin results for neighboring modules
in the sequence.

</details>

<a name="periodalgebraicbundleadic"></a>

<details>
<summary>Relative completion along closed unions · <code>PeriodAlgebraicBundleAdic</code></summary>

[Lean source](../PeriodAlgebraicBundleAdic.lean) · [Supporting files](../PeriodAlgebraicBundleAdic/)

`SharpPeriods.AlgebraicBundleAdic.verified` proves generic finiteness of completed relative de Rham cohomology in a finite polynomial ambient space, compatibility with principal localization, and stability of the closed support condition under arbitrary base change.

The support must satisfy `AlgebraicBundleUnion.Pieces` over the base. This includes a finite closed union with smooth reduced intersections relative to the base. Generic finiteness is in the sense of saturation by a nonzero function on a smooth integral base with a coframe. In the localization statement both bases are Noetherian.

`identify` compares the polynomial quotient after change of coefficients with the algebraic tensor product. `loc_leaf` reduces a smooth support to Kähler forms. `combine` compares the Mayer–Vietoris diagrams on both bases. Equality of radicals is enough for the closed union. The localization assertion concerns cohomology and does not require localization and completion to commute on cochains.

</details>

<a name="periodlocalization"></a>

<details>
<summary>Localization of completed relative differential forms · <code>PeriodLocalization</code></summary>

[Lean source](../PeriodLocalization.lean) · [Supporting files](../PeriodLocalization/)

Import `PeriodLocalization`. The namespace is
`SharpPeriods.Localization`.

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

These results hold for arbitrary commutative rings. The argument
uses Mathlib's base change theorems for Kähler differentials and
the full exterior algebra. Flatness preserves the inclusion of the
degree under consideration. Wedges of differentials coming from
the original ring span that degree over the enlarged ring.

The order of the operations matters. Here the forms are first
localized and then completed along the extended ideal.

</details>

<a name="periodalgebraicbundlecuts"></a>

<details>
<summary>Principal restriction of completed forms · <code>PeriodAlgebraicBundleCuts</code></summary>

[Lean source](../PeriodAlgebraicBundleCuts.lean)

`SharpPeriods.AlgebraicBundleCuts.verified` proves a short exact sequence on each degree of formal relative Kähler forms. It applies to a smooth Noetherian ambient algebra and an arbitrary ideal, for a principal cut by a non-zero-divisor of the base. The quotient carries the extended ideal.

`depth` applies Artin–Rees to the image of scalar multiplication. This gives injectivity on completion and allows one to divide compatible jets. `powers` lifts each ideal power across the cut. `kernel` identifies the kernel on completed differential forms. `polynomial` supplies the principal cut for polynomial ambient algebras after change of coefficients.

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

* [Clearing](../PeriodKoszul/Clearing.lean) lifts a cocycle to an actual Koszul
  cocycle, raising denominators once more to kill any torsion.
* [Vanishing](../PeriodKoszul/Vanishing.lean) uses contraction and a partition of
  unity modulo a power of $I$. It also gives exactness of the
  ordinary augmented complex for a cover of $\operatorname{Spec}R$.
* [Quotient](../PeriodKoszul/Quotient.lean) and [Layers](../PeriodKoszul/Layers.lean) identify
  reductions of a localization with localizations of reductions.
  [Tower](../PeriodKoszul/Tower.lean) corrects successive primitives by boundaries to
  make them compatible. [Exact](../PeriodKoszul/Exact.lean) assembles those primitives
  in Mathlib's `AdicCompletion`.
* [Index](../PeriodKoszul/Index.lean) constructs the unaugmented Čech index and
  identifies the boundary in the algebraic diagram with the usual
  sum over omitted vertices.

</details>

<a name="periodaffinedescent"></a>

<details>
<summary>Affine descent for formal relative de Rham cohomology · <code>PeriodAffineDescent</code></summary>

[Lean source](../PeriodAffineDescent.lean) · [Supporting files](../PeriodAffineDescent/)

Import `PeriodAffineDescent`. The namespace is
`SharpPeriods.AffineDescent`.

* `Trivializations` describes a finite principal cover of a
  single omitted intersection. On each principal open choose one
  retained vertex. Adding that vertex to any smaller intersection
  induces a surjection after inversion, with the prescribed inverse
  image of the ideals. `Near` gives this condition by clearing
  denominators. `near_of_inverse` deduces it from a local inverse
  when the ideals are zero.
* `LocalCover` requires these data separately on the intersections
  indexed only by omitted charts, including the relative intersections.
* `smooth` and `singular` prove that restriction to the retained
  charts is an isomorphism on formal relative de Rham cohomology.
  The latter uses intrinsic cohomology of arbitrary finite-type
  algebras over a complex base algebra.
* `bijective` allows a change of coordinate rings on the retained
  charts. `verified` also preserves the ordinary period pairing.

**Proof**

For a fixed omitted intersection, lift the principal generators
to one of its smooth ambient presentations. Restrict them over
the corner. The additional Čech differential commutes with the
original total differential, and the augmented rows in the new
direction are exact on all completed forms. This last assertion
uses `Koszul.completed_affine` through [`PeriodLocalization`](#periodlocalization).

On each nonempty principal intersection, adjoining the chosen
vertex induces an isomorphism on intrinsic cohomology. The
supported complex of the diagram obtained by adjoining that
vertex is acyclic by a one-vertex contraction. Smooth comparison
transfers acyclicity to the original localized complex. The
finite double-complex argument `Patches.decompose` then descends
acyclicity to the entire corner. The filtration by omitted
vertices in [`PeriodSubcover`](#periodsubcover) completes the proof.

The method allows overlaps which need several principal opens.
No compatible system of smooth generators or local inverses on
the full cover is required.

</details>

<a name="periodleray"></a>

<details>
<summary>Descent for completed affine diagrams · <code>PeriodLeray</code></summary>

[Lean source](../PeriodLeray.lean) · [Supporting files](../PeriodLeray/)

Import `PeriodLeray`. The namespace is `SharpPeriods.Leray`.

An injective map of chart indices selects a subcover and may
reorder its charts. The supported subcomplex consists of cochains
that vanish when every chart index is selected. A corner is a
fixed set of omitted vertices together with all subsets of the
selected vertices. The relative vertex counts as omitted, so the
same argument treats the boundary of the pair.

* `Rows.acyclic` passes from horizontal acyclicity on a supported
  subcomplex to total acyclicity.
* `restriction` proves bijectivity on cohomology when the
  supported subcomplex is acyclic.
* `subcover` reduces this to exactness on every augmented corner.
* `Coordinates.primitive` proves exactness of a corner when its
  rings are localizations at products of principal generators and
  the ideals are extended from the common ring. The generators
  need cover only the ideal-zero locus.
* `verified` gives total acyclicity and bijectivity on cohomology
  directly for a subcover that is principal on every omitted
  intersection.

The proof first filters by the number of omitted vertices and
then by exterior degree. The sign `factor` accounts for the
positions of the fixed vertices in the ordered intersections.
After this change of signs, the identification of localized forms
carries the horizontal differential to the augmented differential
of `Koszul.completed_affine`.

These results apply to the given rings and ideals even when the
rings are singular. A comparison for classes defined using
polynomial ambient embeddings requires an additional argument.

</details>

<a name="periodrefinement"></a>

<details>
<summary>Refinement and the completed de Rham pairing · <code>PeriodRefinement</code></summary>

[Lean source](../PeriodRefinement.lean) · [Supporting files](../PeriodRefinement/)

Import `PeriodRefinement`. The namespace is
`SharpPeriods.Refinement`.

* `total_D` proves that the signed change of indices commutes
  with the differential. The function assigning a coarse chart to
  each fine chart need not be injective or preserve the order.
* `pull` is the refinement on completed cohomology for a commuting
  family of algebra maps preserving the ideals.
* `Matches.same` identifies the ordinary pairings whenever the
  algebra maps induce the inclusions on complex points. It
  initially assumes only that the ambient chart embeddings agree
  under these maps. On each fiber it derives the required cover
  refinement and semialgebraicity of the maps on tame simplices.
* `intrinsic` refines the embedding-independent classes of
  a diagram of singular rings.
* `intrinsic_compares` compares this operation with refinement
  computed using any smooth ambient lift compatible modulo
  the corresponding ideals. `intrinsic_bijective` transfers
  a cohomology isomorphism from such a lift.
* `verified` identifies the restriction and the entire ordinary
  period pairing of the intrinsic refinement.

The signed index map is dual to the map on Čech chains. Repeated
coarse indices give weight zero. The horizontal identity follows
from the alternating face identity and the vertical one from
preservation of the intersection degree when the weight is nonzero.
Evaluation agrees first on smooth germs, then almost everywhere
on tame simplices. Relative singular homology is recovered by
the Čech comparison.

This comparison preserves periods for any refinement with the stated
maps. Bijectivity on algebraic classes requires a separate argument
for a given system of covers.

</details>

<a name="periodcoverindependence"></a>

<details>
<summary>Independence of the affine cover of a scheme pair · <code>PeriodCoverIndependence</code></summary>

[Lean source](../PeriodCoverIndependence.lean) · [Supporting files](../PeriodCoverIndependence/)

Import `PeriodCoverIndependence`. The main namespace is
`SharpPeriods.CoverIndependence`.

Take a complex scheme locally of finite type with affine diagonal,
a closed immersion into it and a map to an affine complex base.
Separated families of finite type over affine bases of finite
type satisfy the scheme hypotheses. Supply two finite affine
covers and their intersection rings, as constructed in
[`PeriodSchemes`](periods.md#periodschemes).

* `compare` canonically identifies the embedding-independent
  formal relative de Rham cohomology groups in every degree.
  The comparison is linear over the base algebra.
* `compose`, `compare_self`, `inverse` and `via_eq` give
  coherence across three covers and independence of the
  intersection rings used on the enlarged cover.
* `Refines.canonical`, `Refines.unique` and
  `Refines.bijective` identify the comparison with the
  restriction map for any choice of subordinate indices.
  The index map need not preserve order or be injective.
* `same` compares the entire ordinary relative period pairings
  on each base domain, for a nonzero base algebra of finite
  type. Frames for the two families can be chosen independently.
* `verified` collects composition, identity, compatibility with
  refinement and preservation of periods.

**Proof**

At each affine intersection of the enlarged cover, use the
principal-open basis of its prime spectrum and compactness to
extract a finite principal cover subordinate to retained charts.
The elements defining these opens generate the unit ideal.
The universal property of the affine intersections gives
inverses after localization. This argument takes place on
schemes and also applies to nonreduced relative subschemes.

Apply [`PeriodAffineDescent`](#periodaffinedescent) to both restrictions from the
union of the covers. To prove coherence, first show that the
signed changes of indices compose. The proof characterizes
each sign by the singleton augmentation, the support condition
and compatibility with the Čech differential. Smooth comparison
passes the composition identity to intrinsic classes. Enlarging
a subordinate refinement proves uniqueness, and using the union
of three covers proves the cocycle identity.

The period comparison uses actual integration on fiberwise
ordinary relative singular classes. This result concerns the
formal relative de Rham model. It does not identify the model
with a mixed Hodge module.

</details>

<a name="periodsubcover"></a>

<details>
<summary>Intrinsic cohomology of a principal subcover · <code>PeriodSubcover</code></summary>

[Lean source](../PeriodSubcover.lean) · [Supporting files](../PeriodSubcover/)

Import `PeriodSubcover`. All results are in
`SharpPeriods.Subcover`.

* `principal` proves that an injective choice of charts induces an
  isomorphism on embedding-independent classes, provided the
  retained charts give a principal cover on each omitted
  intersection. The coefficient algebras have finite type over
  a complex base algebra. They may be singular.
* `verified` identifies this isomorphism with the map preserving
  the ordinary relative period pairing.
* `relative_comparison` and `local_model` compare acyclicity of
  supported subquotients in arbitrary smooth ambient
  presentations of the same singular diagram.
* `singular_corner` constructs the smooth principal presentation
  needed for a single omitted intersection. The principal
  generators need cover only the closed subscheme given by
  the ideal.
* `via_corners` reduces intrinsic invariance to these independent
  local comparisons.

**Proof**

Replacing the ideals on an upper set of vertices by the unit
ideal kills the corresponding completed modules. This gives a
surjective map of graded complexes. Its kernel is acyclic
exactly when restriction induces isomorphisms in all degrees.
Naturality of smooth comparison makes this condition
independent of the smooth presentation. Applying the argument
to the difference between two upper sets isolates a corner.

Choose a polynomial presentation of the corner's coordinate
algebra. Lift the principal generators, localize at their
products, and use the inverse image of the ideal. This gives
surjections with exact inverse images of the ideals on the
whole corner. In the smooth diagram, completed affine vanishing
from [`PeriodLeray`](#periodleray) gives acyclicity. Applying the local
comparison and then the finite filtration by omitted vertices
proves the result for the initial diagram.

No compatible smooth ambient localization diagram for the
whole cover is assumed. The local smooth presentations can be
chosen independently.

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

An `Arrow` consists of compatible such squares on two
diagrams with the same intersection labels. Its total map
commutes with the vertical exterior derivative and the signed
horizontal Čech boundary separately. `Arrow.induced` is the
semilinear map on cohomology for these presentations.

`Arrow.change` is the induced map on the intrinsic classes
from [`PeriodHomotopy`](#periodhomotopy), using polynomial embeddings on
both sides. To compare lifts, first restrict the target
scalars to the old base. The homotopy over that base
identifies lifts agreeing on the closed subscheme. Passing to
the new constants preserves this equality. The resulting map
is independent of the choices of lifts and compatible with
the canonical isomorphisms between embeddings. It respects
identity, composition and equality modulo the ideals.

`Arrow.change_pairs` identifies evaluation after algebraic
pullback with evaluation on the pushforward of the ordinary
relative Betti class. This uses equality of densities on
test germs, integration on continuous tame simplices and
naturality of the Čech augmentation. Algebraic base change
here means a functorial pullback and the compatibility of
period values. No assertion of a cohomology base-change
isomorphism for arbitrary morphisms or singular fibers is needed.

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

**Restriction**

`Reindex.natural` proves that the formal-smooth comparison
commutes with a change of coefficient rings.
`Reindex.square` proves that simultaneous refinements of
two diagrams preserve the pullback on intrinsic
cohomology. The index map may identify charts.
`Reindex.independent` compares arbitrary changes of the
two affine covers by taking unions and restricting
to the retained subcovers. On schemes the map of
total spaces over the parameter change determines this
pullback.

`Patch.Map.pull` acts on the completed relative
Čech–de Rham class through any regular map of affine
parameter schemes over the base. Either family diagram
may be chosen independently. `pull_comp` and `pull_id`
prove functoriality as semilinear maps of the underlying
cohomologies.

**Germs**

`LocalClass.same_iff` says that two representatives
give the same germ precisely when their restrictions
are equal in the intrinsic cohomology of a single
affine neighborhood. The point can be nonclosed.
The finite sets of representatives needed to define
any algebraic operation can be put on a single chart.
Even though the diagrams range over rings in a fixed
universe, `germSmall` and `sectionSmall` prove that the
stalks and sections themselves admit models in that
universe.

`LocalClass.algebraic_gluing_iff` identifies agreement
of the classes on affine neighborhoods of common
complex points with existence of a unique section on
the union of the scheme opens. `LocalClass.generated_eq`
therefore identifies the two nonaffine generator
languages **with identical format and degree labels**.

**The universal property**

`LocalClass.Universal.bijective` identifies maps from the
underlying sheaf to any Zariski sheaf of sets with
families of maps on the affine relative cohomologies
commuting with restriction. This proves the universal
property of sheafification on the affine basis.
`Universal.Family.lift` constructs the global value by
gluing over an arbitrary open.

**Modules and periods**

`LocalClass.underlying` identifies the sheaf of sets
obtained by forgetting the module structure.
For any scheme open `V` the regular functions in
`Γ(S, V)` act on these same sections. Restriction
is semilinear with respect to restriction of
regular functions.
`LocalClass.linear_value` gives the specialization law
for every complex point of the open and every relative
Betti class. Equivalently, `LocalClass.evaluate` is a
semilinear map of the algebraic sections to the dual
of ordinary complex Betti homology of the categorical
fiber. It uses the ring map evaluating regular functions
at the point.

`LocalClass.module_generator` and
`LocalClass.module_estimates` apply the results of
`PeriodLocalPeriods` to arbitrary sections of this sheaf. These constructions establish
the algebraic module structure and functoriality of
representatives on affine neighborhoods. They do
not assert local freeness or identify the sheaf
with a derived direct image or a smooth mixed Hodge
module of the manuscript. See the
[description of the period languages](periods.md#periodlocalperiods)
for the continuation hypothesis and degree conventions.

</details>

## Constructing the Gauss–Manin connection

A lift of a relative cocycle to absolute forms gives a [connecting map](#periodconnecting). Follow the action through completion and gluing to the sheaf. [Local freeness](#periodalgebraicbundlefree) here uses coherence as well as the connection.

<a name="periodcoframe"></a>

<details>
<summary>The algebraic Gauss–Manin connecting map · <code>PeriodCoframe</code></summary>

[Lean source](../PeriodCoframe.lean) · [Supporting files](../PeriodCoframe/)

Import `PeriodCoframe`. The namespace is `SharpPeriods.Coframe`.
The bundled statement is `verified : Claims`.

**Affine forms**

* `relative` constructs differential coordinates from an ordinary
  smooth presentation. `finite` gives coordinates over the complex
  numbers for a finite extension of a rational function field.
  `Coordinates.absolute` combines the two constructions.
* `Coordinates.rule` proves the chain rule for module-valued
  derivations. `Coordinates.basis` identifies the Kähler one-forms
  with coordinate tuples.
* `Coordinates.forms` identifies each algebraic form degree with
  its alternating coefficients. `DeRham.exterior` identifies the
  source with the exterior power of Kähler differentials.
  `Coordinates.derivative` and `Coordinates.pullback` give the
  naturality identities. The inverse uses contraction and division
  by the exterior degree in characteristic zero.

**Diagrams and connections**

`Diagram.delta` uses the exterior derivative and signed algebraic
pullbacks. `Model.cohomology` compares its cohomology with the
coordinate complex. `Coordinates.vanishes` bounds the live degrees
in the product used to represent mixed forms.

`Ordinary.kernel` and `Ordinary.unique` prove that the kernel of
projection to relative forms consists of sums of wedges by base
differentials, with unique relative coefficients. For a relative
cocycle lift it to any absolute cochain, differentiate there and
decompose the result. The relative coefficients are closed, and
their classes are the Gauss–Manin derivatives. `Ordinary.existsUnique`
characterizes the flat connection by this rule on *every* lift
and decomposition.

`Connecting.iff_sections` characterizes independent horizontal
families by intrinsic exterior differential reduction identities
modulo coboundaries. `proper`, `smooth_pair` and `projective`
give geometric origin. `unrestricted` yields analytic-language
graphs on arbitrary semialgebraic cuts of a regular algebraic base
when this reduction realizes the specified matrix. No separate
flatness, singularity, or monodromy assumptions enter these results.

These are cohomology computations on finite diagrams of smooth
ambient algebras. Passing from an arbitrary singular family to a
diagram of this kind requires a separate geometric comparison.

</details>

<a name="periodconnecting"></a>

<details>
<summary>Computing the intrinsic connection on absolute forms · <code>PeriodConnecting</code></summary>

[Lean source](../PeriodConnecting.lean) · [Supporting files](../PeriodConnecting/)

Import `PeriodConnecting`. The statements are in
`SharpPeriods.FormalConnection` and the combined theorem
is `SharpPeriods.Connecting.verified`.

* `base_change` proves horizontality for morphisms over
  arbitrary base maps and related vector fields. Classes
  coming from absolute cohomology are horizontal.
* `connecting` and `every_lift` compute the connection
  by lifting the representative to the absolute de Rham
  complex, differentiating there and contracting with
  the base field. The result is independent of both lifts.
* `adjusted` prescribes the actual cochain representatives
  of the derivatives simultaneously for a list of vector
  fields dual to base coordinates.
* `intrinsic_system` supplies absolute cochains for a
  finite linear system of intrinsic classes. Projecting
  gives representatives of the specified classes.
  Contracting each absolute coboundary gives exactly the
  prescribed linear combination of these representatives.

**Construction**

Regard the same coordinate algebras over the ground
field and project absolute forms to relative forms.
Projection is surjective at the completion ideal,
also on cochains of each total degree. Restriction
of scalars makes a lift of a vector field into an
absolute vector field. Its absolute action is
homotopic to zero by Cartan's identity. Projecting
this homotopy gives the connecting formula.

Adding the differential of a base function wedged
with a lower-degree absolute cochain does not change
the relative projection. Contraction of this term
projects to the derivative of the base function
times the original relative cochain. This permits
adjusting all the cochain identities simultaneously.
No choice of a basis of cohomology is needed.

</details>

<a name="periodformalconnection"></a>

<details>
<summary>The flat connection on formal relative de Rham classes · <code>PeriodFormalConnection</code></summary>

[Lean source](../PeriodFormalConnection.lean) · [Supporting files](../PeriodFormalConnection/)

Import `PeriodFormalConnection`. The namespace is
`SharpPeriods.FormalConnection`.

* `gauss` constructs a flat connection on the intrinsic
  cohomology of any finite diagram of finite-type algebras
  over a complex base algebra. Its arguments are complex
  derivations of the base. It is linear in the vector field,
  additive on classes, and satisfies the Leibniz and Lie
  bracket identities.
* `natural` and `horizontal` give compatibility with
  morphisms and arbitrary refinements of diagrams.
* `Vector.identifies` compares with the Lie derivative of
  compatible vector fields on any smooth ambient presentation.
* `scheme`, `independent` and `verified` construct the
  corresponding connection for a scheme pair. The comparison
  of unrelated affine covers is horizontal.

**Construction**

Keep the ambient polynomial variables fixed and differentiate
the base coefficients. The lifted derivations commute with
renaming variables. Their Lie derivatives act on genuine
Kähler forms by differentiating the coefficient and acting
on each entry of the differential word. A first-order jet
module with a twisted scalar action proves that these
operations respect the relations of the exterior algebra.

A Lie derivative loses at most one order in any chosen ideal.
It therefore extends to the adic completion. No tangency
to the possibly singular family is required. The derivative
commutes with both differentials of the total Čech complex.
The Lie bracket identity already holds on polynomial
ambient cochains.

Under an algebra homomorphism the difference of two lifts
of the same base field defines a relative tangent vector
along the homomorphism. Contracting along this vector gives
an explicit chain homotopy for the difference of the two
cochain actions. This gives independence of lifts and
horizontality on cohomology even when the chosen vector
fields do not commute with the morphism.

The construction does not require the cohomology groups
to be finite modules. Comparing these algebraic groups
and their connection to a full topological local system
is a separate assertion.

</details>

<a name="periodalgebraicbundlegm"></a>

<details>
<summary>The Gauss–Manin operator from absolute cochains · <code>PeriodAlgebraicBundleGM</code></summary>

[Lean source](../PeriodAlgebraicBundleGM.lean) · [Supporting files](../PeriodAlgebraicBundleGM/)

`SharpPeriods.AlgebraicBundleGM.verified` gives the formula, naturality and principal freeness statements in `Claims`. The input is the projection to relative cochains and insertion of base coordinate differentials. A relative cocycle lifts to an absolute cochain. Its differential is a sum of the coordinate differentials wedged against new absolute cochains. The new relative classes are independent of these choices and are the covariant derivatives.

`Connection` proves that uniqueness in exterior degree one and the symmetry relation in exterior degree two imply integrability. It constructs the Weyl action, proves the Leibniz rule for all algebraic base coefficients and treats functoriality. Contraction against lifted base directions suffices for the exterior identities. `Frame` extracts the finite algebraic basis after localization when the Weyl module is holonomic. The basis statement includes the original cohomology generators and one denominator that clears every class by a sufficiently large power.

</details>

<a name="periodalgebraicbundlewitness"></a>

<details>
<summary>The formal derivative as an absolute de Rham witness · <code>PeriodAlgebraicBundleWitness</code></summary>

[Lean source](../PeriodAlgebraicBundleWitness.lean) · [Supporting files](../PeriodAlgebraicBundleWitness/)

`SharpPeriods.AlgebraicBundleWitness.verified` proves `Claims`.
Over a smooth base with differential coordinates, any relative
completed Čech class computed on a polynomial presentation of
the intersection rings gives a class of the ordinary Kähler
diagram. Its image and the images of its formal Gauss–Manin
derivatives admit a **single** absolute witness. The exterior
differential of an absolute lift equals the sum of the coordinate
differentials wedged with lifts of those derivatives, with the
Čech column signs.

* `Form.insert` computes the kernel of reduction to relative forms
  after adic completion by exactness for finite modules.
* `Absolute.formal` contracts the resulting expression and uses
  the formal connecting theorem. `Absolute.along` restricts it
  along a morphism of ambient diagrams.
* `intrinsic` applies this to the projection onto the intersection
  rings themselves. These rings can be singular. On submersive
  diagrams `derivative` recovers the Kähler Gauss–Manin operator.

The witness uses only ordinary absolute forms after restriction.
This permits transport of the differential equation to smooth
hypercover terms even when the family is singular.

</details>

<a name="periodalgebraicbundlesheaf"></a>

<details>
<summary>The intrinsic module sheaf and its algebraic connection · <code>PeriodAlgebraicBundleSheaf</code></summary>

[Lean source](../PeriodAlgebraicBundleSheaf.lean) · [Supporting files](../PeriodAlgebraicBundleSheaf/)

`SharpPeriods.AlgebraicBundleSheaf.source` is a sheaf of modules on the actual scheme. Its sections on all Zariski opens are canonically linearly isomorphic to the completed relative cohomology sections of `LocalPeriods.LocalClass.modules`. This change of universe makes the sheaf an object of Mathlib's ordinary category of scheme modules. It retains all the original sections, including classes with zero periods.

There is a unique algebraic connection computing the completed Čech Gauss–Manin operator on every smaller affine site. Over a smooth homologically stable stratum the period comparison to any regular realization of the Betti direct image is a unique morphism of left algebraic D-modules. For a relatively smooth pair this morphism is an isomorphism of left D-modules on the whole stratum.

- [Source](../PeriodAlgebraicBundleSheaf/Source.lean) proves smallness of the stalks and sections using cofinal affine neighborhoods. It realizes the original sheaf as a scheme module, with explicit compatibility of restriction.
- [Restriction](../PeriodAlgebraicBundleSheaf/Restriction.lean) prolongs vector fields to arbitrary affine sites. Étale uniqueness, base change and independence of the cover give equality of the derivatives of any two representatives of the same germ.
- [Germs](../PeriodAlgebraicBundleSheaf/Germs.lean) proves the Leibniz rule, flatness and restriction compatibility, and constructs the intrinsic connection.
- [Comparison](../PeriodAlgebraicBundleSheaf/Comparison.lean) identifies regular-function evaluations, proves linearity on all opens and derives horizontality and D-linearity from the calculation on each affine chart. Relative smoothness gives a two-sided D-linear inverse.
- [The main statements](../PeriodAlgebraicBundleSheaf.lean) include uniqueness, commutativity under comparison of regular realizations, and `verified : Claims`.

This connection exists even without a smooth base or a coherence hypothesis on the source. The conclusion about the full algebraic D-action uses smoothness of the base. The intrinsic scheme construction requires a separated morphism of finite type and a closed relative part.

</details>

<a name="periodalgebraicbundleaction"></a>

<details>
<summary>Full differential operators on a smooth complex scheme · <code>PeriodAlgebraicBundleAction</code></summary>

[Lean source](../PeriodAlgebraicBundleAction.lean) · [Supporting files](../PeriodAlgebraicBundleAction/)

`SharpPeriods.AlgebraicBundleAction.verified` proves `Claims`. On every smooth complex scheme and every sheaf of modules, `equivalence` identifies a flat algebraic connection with a compatible left action of the ring of all finite-order differential operators on each affine open. `underlying` recovers the original connection. `linear_iff`, `iso` and `uniquely` characterize the morphisms and unique matching isomorphisms by their full left actions.

The definition of finite order in `AlgebraicBundle.Operators` uses iterated commutators with multiplication by arbitrary functions. The theorem does not require coordinates, a free tangent module, or local freeness of the sheaf.

* `Symbol` splits the finite projective module of Kähler differentials using differentials of generators. With the resulting functions and vector fields, Euler contraction acts by the degree on the leading part of a differential operator.
* `Length` proves the same identity modulo shorter words in any ring with scalar and vector field operations obeying the product and bracket rules.
* `Generation` and `Universal` apply the two identities to the simultaneous action on the algebra and on the module. The first projection identifies the ring generated by these pairs with the full differential operator ring. The second projection supplies the unique left action.
* `Restriction` proves that an étale homomorphism detects all differential operators on the target algebra. Operators on a smooth source extend uniquely and intertwine any compatible map of modules.
* `Sheaf` applies this to the restriction maps on the affine site. A morphism of sheaves commutes with every operator exactly when it commutes with all covariant derivatives.

</details>

<a name="periodalgebraicbundlefree"></a>

<details>
<summary>Coherent modules with algebraic connection · <code>PeriodAlgebraicBundleFree</code></summary>

[Lean source](../PeriodAlgebraicBundleFree.lean) · [Supporting files](../PeriodAlgebraicBundleFree/)

The closed entry point is `SharpPeriods.AlgebraicBundleFree.verified : SharpPeriods.AlgebraicBundleFree.Claims`. On a smooth complex scheme, a sheaf of modules of finite presentation with a flat algebraic connection is locally free. The same holds for an action of the sheaf of finite-order differential operators. The criterion uses the original scheme, sheaf and operators throughout.

**From the Leibniz rule to free stalks**

- `Relations` chooses minimal generators of a finite module over a Noetherian local ring. Every coefficient of every relation lies in the maximal ideal. Differentiability of the relations then puts all their coefficients in every power of that ideal. The Euler field for local parameters acts on the initial forms of degree k by multiplication by k. Krull intersection gives linear independence.
- `Stalks` realizes any finite relation of germs as a relation of sections on a smaller affine open. Étale coordinates centered at a complex point generate the maximal ideal of its local ring. The prolonged vector fields are induced from fields on every smaller affine. The Leibniz identity alone gives the required differentiability.

**From stalks to the sheaf**

- `Generators` proves local surjectivity for an epimorphism of sheaves of modules on the open site. A finite local generating family generates the module of germs. Every scheme point on a smooth complex base specializes to a complex point inside an affine neighborhood.
- `Matrix` computes entries, products, restrictions and descents through the cokernel in a local presentation.
- `Spread` lifts a basis of a free stalk to a neighborhood. The equations express a left inverse on the new basis, vanishing on the old relations and a right inverse on the old generators. They hold on a common open since there are finitely many. This neighborhood result applies to an arbitrary scheme. On a smooth complex scheme the complex-point neighborhoods cover by specialization.

`coherent` supplies the Mathlib local-freeness instance. `results` yields the entire `AlgebraicBundle.Conclusions` package with finite presentation as the algebraic finiteness hypothesis. In particular, the graph theorem retains its assumptions on regularity and monodromy or on arithmetic origin. Freeness alone does not imply those properties.

</details>

<a name="periodfreeconnection"></a>

<details>
<summary>Realizing a flat module on an affine scheme · <code>PeriodFreeConnection</code></summary>

[Lean source](../PeriodFreeConnection.lean) · [Supporting files](../PeriodFreeConnection/)

[Theorem.lean](../PeriodFreeConnection/Theorem.lean) exports `SharpPeriods.FreeConnection.verified`.
The inputs are algebraic differential coordinates, a finite free
module, and a Leibniz action of algebraic vector fields with zero
curvature.

* [Flat.lean](../PeriodFreeConnection/Flat.lean) and [Restriction.lean](../PeriodFreeConnection/Restriction.lean)
  extend the operator by the chain rule and prove flatness and
  compatibility with changes of rings and frames.
* [Model.lean](../PeriodFreeConnection/Model.lean) constructs the connection on the actual
  free sheaf of the affine scheme. [Dual.lean](../PeriodFreeConnection/Dual.lean) identifies
  its complex covectors and the evaluation of sections.
* [Compare.lean](../PeriodFreeConnection/Compare.lean) recovers the isomorphism on flat
  cohomology germs from the differential equations for a locally
  transported basis of periods. See also the comparison of the
  [shifted relative direct image](../PeriodGeometricPeriods/Model.lean).
* [Arithmetic.lean](../PeriodFreeConnection/Arithmetic.lean) transports global nilpotence
  from the module over its fraction fields to the connection in
  every smooth scheme chart.

</details>

<a name="periodalgebraicbundle"></a>

<details>
<summary>Periods on a smooth scheme · <code>PeriodAlgebraicBundle</code></summary>

[Lean source](../PeriodAlgebraicBundle.lean) · [Supporting files](../PeriodAlgebraicBundle/)

The entry point is `SharpPeriods.AlgebraicBundle.verified : SharpPeriods.AlgebraicBundle.Claims`. The input is a mathlib scheme smooth over `Spec ℂ` and a locally free sheaf of modules of finite type. A flat algebraic connection acts on the sections of this sheaf. A left action of the ring of differential operators also gives such a connection.

**Reading the proof**

1. `Sheaf` derives a finite basis, natural under restriction, near any scheme point. `Atlas` and `Chart` refine inside any prescribed open, present the smooth algebra by implicit polynomial equations and identify its complex points. `Implicit` splits the realization into finitely many semialgebraic connected pieces. `Chart.etale` proves étaleness of the parameters. `Chart.function_field` identifies the field of each piece with the entire scheme stalk at a generic point.
2. `Stalk` defines a fiber functional using the character of the scheme stalk. In `Connection` a horizontal dual section is holomorphic and differentiates evaluations by the connection rule. `Fields` and `Frames` prove that one coordinate frame suffices to check this rule on all affine opens. `Local` solves the equation and proves uniqueness of germs. `Transport` constructs the covering of the complex points. `Monodromy` derives linear path transport, homotopy invariance and the criterion for a scalar to be independent of the path.
3. `Operators` defines finite order by iterated commutators with multiplications. `DModule.connection` gives a flat connection for any compatible left action on the sections extending the scalar action. `FieldPoint` and `Pullback` construct the pullback at any field-valued point by scalar extension of the stalk. `FieldPoint.exists_derivative` characterizes the pulled-back derivative by its Leibniz rule and values on local algebraic sections. `FieldPoint.connection` proves integrability for all field derivations.
4. `Traits` defines `RegularSingular` by a full finitely generated lattice stable under the Euler operator at each place of each algebraic curve mapping generically to the scheme. The place need not have a center there. `Rational` adds rational exponents. Both predicates agree with their matrix tests on all charts. `Disc` transports the fundamental matrix on an algebraic punctured disc into the dual bundle on the upper half-plane. Each column locally comes from an ambient horizontal section. The positive deck generator has precisely the given monodromy matrix. `Criterion` deduces `Rational` from `RegularSingular` and quasi-unipotence for horizontal disc frames.
5. In `Geometric`, `Origin` asks for `Mixed.Origin` of the pulled-back connection over the function fields of the components in separating transcendence coordinates. `Chart.matrix_differential` identifies its entries with the implicit system. Both `Rational` and `Origin` imply `DefinableFrames`.
6. `Periods` handles restrictions using regular functions. `Loci` allows finite unions across charts, multiple outputs, local or global sections and external real parameters. `Locus.based` needs one initial functional per path component. `Locus.assemble` permits relations whose membership is independent of the path. `Stratum.definable` combines finitely many strata. `Claims.sharp` and `Claims.intermediate` put the resulting languages in the period theorem.

**Scope**

These results are qualitative for the additional smooth-stratum generators. The effective bounds in `Realized.Conclusion` refer to the specified input templates. The bundle theorem itself does not assert that arbitrary derived direct images of algebraic pairs meet its regularity or geometric origin hypotheses. The entire functional can have nontrivial monodromy when the output is single-valued.

</details>

<a name="periodalgebraicbundleinverse"></a>

<details>
<summary>Inverse image of comparable algebraic connections · <code>PeriodAlgebraicBundleInverse</code></summary>

[Lean source](../PeriodAlgebraicBundleInverse.lean) · [Supporting files](../PeriodAlgebraicBundleInverse/)

Import `PeriodAlgebraicBundleInverse`. The public statements are in
`SharpPeriods.AlgebraicBundleInverse`. The closed proposition `Claims` and
proof `verified` collect the two isomorphism theorems.

* `inverse` takes a morphism of smooth complex schemes, vector bundles
  with integrable connections and an identification of the horizontal duals
  along the morphism. The source connection passes the curve test with
  rational exponents. The target connection is regular singular. There is
  a unique isomorphism from the categorical pullback of the target bundle
  to the source bundle which realizes the fiber identifications and
  intertwines differentiation.
* `geometric` gives this isomorphism for compatible Betti realizations.
  The characterization `Agrees` tests **all** regular sections on **all**
  opens and **all** Betti classes on each fiber. `Parallel` is the pullback
  connection formula in every compatible pair of étale frames. It tests
  every derivation on the source algebra and contracts the target
  derivatives against the derivatives of the pulled-back coordinates.
  The morphism need not be dominant.

`Universal` proves that any morphism to the direct image sending local
bases to local bases satisfies the pullback universal property. It uses
sheaf gluing with arbitrary modules as the receiving objects.
`Coordinates` shows that a change of basis extends across a ring map,
including the restriction maps of the structure sheaf.
`Charts` identifies a single algebraic change of basis for every
transposed section on a pair of affine charts. The root compares the
actual algebraic derivations with the operators on free scheme modules.

The isomorphism uses Mathlib’s `Scheme.Modules.pullback` and
`pullbackPushforwardAdjunction`. Its uniqueness is relative to the specified
identification of the local systems. In particular this does not assert
that a connection on a bundle has a trivial automorphism group.

</details>

<a name="periodalgebraicbundlerestriction"></a>

<details>
<summary>Restriction and comparison of regular sections · <code>PeriodAlgebraicBundleRestriction</code></summary>

[Lean source](../PeriodAlgebraicBundleRestriction.lean) · [Supporting files](../PeriodAlgebraicBundleRestriction/)

`SharpPeriods.AlgebraicBundleRestriction.verified` proves `Claims`. Let `f : X ⟶ Y` be any morphism of smooth complex schemes. Let the connection `F` on the vector bundle `M` on `X` satisfy the rational curve test, and let `G` on the vector bundle `N` on `Y` be regular singular. An `ArithmeticPullback.Identifies` gives fiberwise complex linear identifications of the duals carrying horizontal lifts along paths. It has no algebraicity or definability condition.

* `comparison` and `geometric` give the unique matching sheaf isomorphism on the same base, commuting in both directions with the full ring of differential operators.
* `restriction` gives a unique regular section on every open `U` of `X` mapping into the domain of a given regular section on `Y`. The evaluations agree on every dual vector under the specified identification.
* `morphism` gives a unique sheaf morphism from `N` to the direct image of `M` inducing the matching sections.
* `periods` states the section result using ordinary relative homology classes and their evaluations for any compatible geometric realizations.

The proof passes to independent affine frames, applies the full comparison theorem to the pulled-back connections, recovers regular coefficients from global sections on the affine source, and glues by uniqueness on complex points. It allows base maps with non-dense image.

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

[Cotangent.lean](../PeriodGenericSmooth/Cotangent.lean) uses both parts of the Jacobi–Zariski
sequence. A split injection on differentials gives projectivity of the
relative differentials and vanishing of first cotangent homology.
[Local.lean](../PeriodGenericSmooth/Local.lean) tests splitting over the residue field.
[Generic.lean](../PeriodGenericSmooth/Generic.lean) applies this to every prime above the
generic point using characteristic zero. The complement of the smooth
locus is closed and misses that fiber. The disjoint prime ideal lemma
gives a single denominator.

</details>

<a name="periodalgebraicbundlediagram"></a>

<details>
<summary>Smooth affine diagrams · <code>PeriodAlgebraicBundleDiagram</code></summary>

[Lean source](../PeriodAlgebraicBundleDiagram.lean) · [Supporting files](../PeriodAlgebraicBundleDiagram/)

`SharpPeriods.AlgebraicBundleDiagram.verified` proves both assertions of `Claims`. A `Rings K G` diagram consists of algebras over the complex base algebra K, with arrows of the finite shape G. Two-step compositions cancel in the free complex vector space on algebra maps. The topology on the complex points is the ordinary pointwise topology.

* [`Rings.lean`](../PeriodAlgebraicBundleDiagram/Rings.lean) constructs the relative and absolute Kähler complexes, with signed vertical differential and the weighted sum of pullbacks. Over a smooth affine coordinate base, relative smoothness implies Weyl holonomicity and the integral center criterion on cohomology.
* [`Comparison.lean`](../PeriodAlgebraicBundleDiagram/Comparison.lean) integrates absolute forms against semialgebraic simplices and compares to arbitrary singular cochains. The filtered comparison argument works for any finite diagram of smooth affine complex algebras.
* [`Grade.lean`](../PeriodAlgebraicBundleDiagram/Grade.lean) restricts comparison and the Gauss–Manin action to the cohomology of any specified total degree. The degree includes the level of the node.
* [`Dual.lean`](../PeriodAlgebraicBundleDiagram/Dual.lean) identifies the degree-k part of ordinary cochain cohomology with the linear dual of degree-k homology. Its formula evaluates on the total singular cycle. It respects continuous maps of diagrams.

`Rings.perfect` combines these results into a bijection to the dual of `Diagram.System.Betti k`. Absolute smoothness suffices for this statement. No finite-generation assumption on the singular chains is needed. The specialization of the relative complex to individual base points is a separate question.

</details>

<a name="periodalgebraicbundlerelative"></a>

<details>
<summary>Relative Kähler forms on affine families · <code>PeriodAlgebraicBundleRelative</code></summary>

[Lean source](../PeriodAlgebraicBundleRelative.lean) · [Supporting files](../PeriodAlgebraicBundleRelative/)

`SharpPeriods.AlgebraicBundleRelative.verified` states the kernel of the absolute-to-relative projection, the cotangent criterion for submersivity and the arithmetic and holonomic Weyl properties in an aligned coordinate sheet.

`Forms` computes the kernel from the universal Kähler relations. `Submersion` constructs the contractions and proves functoriality over the base. `Aligned` compares the actual cohomological connecting operator with the Weyl module of an affine sheet projected in all its vertical variables. `Standard` splits the cotangent sequence, obtains the coordinate charts by composing Mathlib submersive presentations and proves a binary principal-open descent principle for smooth relative algebras. The operator is independent of the lifted vector fields. These are needed only to prove the exterior identities.

</details>

<a name="periodalgebraicbundlebase"></a>

<details>
<summary>Base change and fiber homology · <code>PeriodAlgebraicBundleBase</code></summary>

[Lean source](../PeriodAlgebraicBundleBase.lean) · [Supporting files](../PeriodAlgebraicBundleBase/)

`SharpPeriods.AlgebraicBundleBase.verified` gives the two assertions in `Claims`. Integration of an absolute class commutes with any map of finite affine diagrams over a homomorphism of complex algebras. Taking the diagram of tensor products with a new base preserves the complex singular homology of every fiber.

[`Change.lean`](../PeriodAlgebraicBundleBase/Change.lean) defines the canonical pullback of relative forms and their cohomology. It commutes with the total grading and is semilinear for base coefficients. [`Points.lean`](../PeriodAlgebraicBundleBase/Points.lean) proves a Cartesian property in the ordinary topology. Maps into the base and the original diagram of points with equal parameter have a unique joint lift to the new diagram, continuously in any auxiliary parameter. This gives the pointwise identification with the original fibers. The root combines this with the cohomological comparison.

The pullbacks on relative cohomology are defined without a freeness hypothesis. These statements alone do not imply that algebraic cohomology commutes with arbitrary base change.

</details>

<a name="periodalgebraicbundledescent"></a>

<details>
<summary>Relative cohomology of smooth affine families · <code>PeriodAlgebraicBundleDescent</code></summary>

[Lean source](../PeriodAlgebraicBundleDescent.lean) · [Supporting files](../PeriodAlgebraicBundleDescent/)

`SharpPeriods.AlgebraicBundleDescent.verified` proves `Claims` for a smooth algebra over a smooth affine complex base with a commuting differential coordinate frame. The Gauss–Manin module on relative de Rham cohomology is holonomic and satisfies the integral Weyl center criterion. Over a domain it has a finite independent generating family after inverting one nonzero base element.

[`Mayer.lean`](../PeriodAlgebraicBundleDescent/Mayer.lean) adapts the principal affine cover argument of [`PeriodSmoothDescent`](#periodsmoothdescent) to relative Kähler forms. [`Binary.lean`](../PeriodAlgebraicBundleDescent/Binary.lean) expresses the two restrictions and their overlap as a complex with three rows. The wedge signs and the action on the overlap are chosen so the restriction map respects the Gauss–Manin action. The root module applies this construction along the standard smooth cover supplied by [`PeriodAlgebraicBundleRelative`](#periodalgebraicbundlerelative).

The argument uses the cohomology of the entire series of forms. The statement of `Claims` does not assert comparison after specialization.

</details>

<a name="periodalgebraicbundleperiod"></a>

<details>
<summary>Relative Kähler cohomology and ordinary singular classes · <code>PeriodAlgebraicBundlePeriod</code></summary>

[Lean source](../PeriodAlgebraicBundlePeriod.lean) · [Supporting files](../PeriodAlgebraicBundlePeriod/)

Import `PeriodAlgebraicBundlePeriod`. The statements are in
`SharpPeriods.AlgebraicBundlePeriod`. The closed proposition `Claims`
and its proof `verified` collect the base change, continuity and
comparison results.

`period S E x k v b` integrates a degree-`k` relative class on a
finite diagram of affine rings against an ordinary singular Betti
class on the fiber at the complex point `x`. The construction does
not require smoothness. `Functional` shows that the absolute
integration map descends through the relative complex. The tangent
readings annihilate every base differential on each fiber.

`natural` compares the pullback of a de Rham class with the
pushforward of a cycle under a morphism of diagrams over any algebraic
map of affine bases. `value` identifies the pairing with integration
on an ordinary affine model of a fiber, and `realize` matches the
pairing used to construct the arithmetic connection. `continuity`
applies the truncated Stokes argument to the resulting cohomological
period on a lifted coordinate segment.

</details>

<a name="periodalgebraicbundletransport"></a>

<details>
<summary>Analytic variation of the de Rham comparison · <code>PeriodAlgebraicBundleTransport</code></summary>

[Lean source](../PeriodAlgebraicBundleTransport.lean) · [Supporting files](../PeriodAlgebraicBundleTransport/)

`SharpPeriods.AlgebraicBundleTransport.verified` proves `Claims`. The diagram Gauss–Manin connection exists on a dense open set and is arithmetic. On any open set where the hypotheses of `solves` hold, integration against a parallel family of ordinary homology classes gives a horizontal functional.

The hypotheses of `solves` are a smooth affine complex base, a finite diagram `S` of smooth relative affine algebras, a `Ready` basis in degree `k`, and a family `b` of ordinary total singular homology classes parallel over an open set. Here `Parallel` uses equality of the endpoint classes in the total homology of the pullback over each path. It imposes no differentiability on the family or the paths. `FreeConnection.Solves` asserts analyticity and the dual differential equation after every holomorphic probe of the affine scheme. All period rows are obtained from the actual integration pairing on the fibers.

* `Forms` corrects absolute representatives by forms with one base differential. Their differentials then agree with the Gauss–Manin coefficient formula modulo terms with at least two base differentials.
* `Weighted`, `Extension` and `Carrier` evaluate these identities on arbitrary analytic test germs. Stokes and the commutation of weighted integration with diagram arrows give a total cocycle along one base coordinate. The two-differential terms vanish there by alternation.
* `Locus` and `Fiber` lift this cocycle to ordinary cohomology by compact exhaustion and the comparison for tame simplices. Restriction to each fiber gives the corresponding weighted sum of its periods. Homology over the path makes the two endpoint evaluations agree.
* `Column` realizes analytic weights by adjoining polynomial variables to the rings used for evaluation. `Window` constructs local coordinates and the fundamental matrix of the dual system. The weighted period is constant along each coordinate line, so the original period is recovered from the fundamental solution and its value at the center.
* `Probe` applies the chain rule and transports the result to the free algebraic connection on the scheme.

The existence of local parallel Betti sections and the descent from smooth diagrams to singular pairs are separate topological steps. The variation theorem applies to any sections satisfying the stated homological transport law.

</details>

<a name="periodalgebraicbundlecurve"></a>

<details>
<summary>The differential equation of an affine family · <code>PeriodAlgebraicBundleCurve</code></summary>

[Lean source](../PeriodAlgebraicBundleCurve.lean) · [Supporting files](../PeriodAlgebraicBundleCurve/)

The closed statement `SharpPeriods.AlgebraicBundleCurve.Claims` is proved by `verified`.

For any smooth affine coordinate sheet over ℂ with a chosen first coordinate and any additional finite set of forbidden values, `exists_family` constructs a nonzero polynomial and a family after inverting its value in the affine algebra. `Arrow.dense`, `Arrow.torsion` and `Arrow.frame` prove localization of actual relative cohomology by clearing denominators in alternating cochains and coboundaries.

`Family.bijective` identifies the localized relative cohomology with the free module of rows over the punctured line. `Family.correction` computes the derivative of each representative as the representative of its covariant derivative plus an explicitly chosen relative coboundary. `Family.connection` gives the induced Gauss–Manin operator. `Family.nilpotent` proves global nilpotence of the generic matrix using the integral Weyl criterion on the localized sheet. These results impose no regularity or monodromy condition on the input.

`Family.realize` converts any pole-free rational row on the punctured line into an algebraic row on the localization. `Family.solves` and `Family.integrate` identify the algebraic and analytic differential equations, with the matrix acting on the right.

`Cone` and `Excision` supply exact cyclic sequences for relative cochains, the comparison lemma for a commuting square, and the equivalence of excision and Mayer–Vietoris for that square. These are linear-algebraic statements. The comparison with the Betti cohomology of a sheet requires additional work.

</details>

<a name="periodalgebraicbundlecut"></a>

<details>
<summary>Specializing a smooth affine family · <code>PeriodAlgebraicBundleCut</code></summary>

[Lean source](../PeriodAlgebraicBundleCut.lean) · [Supporting files](../PeriodAlgebraicBundleCut/)

`SharpPeriods.AlgebraicBundleCut.verified` constructs a free relative cohomology model, in any fixed total degree, over a nonempty principal open of a smooth irreducible coordinate base. It proves that integration of the chosen basis gives bijective coordinates on ordinary complex homology at **every** point of that open.

* [`Forms.lean`](../PeriodAlgebraicBundleCut/Forms.lean) proves boundedness, projectivity and flatness of modules of smooth Kähler forms. For a principal coordinate quotient, it shows directly on the universal alternating symbols that the kernel of pullback is exactly the multiples of the parameter.
* [`Slice.lean`](../PeriodAlgebraicBundleCut/Slice.lean) proves specialization of a basis along a regular coordinate cut by the short exact sequence of complexes. Freeness of the whole cohomology ensures that the connecting map vanishes.
* [`Open.lean`](../PeriodAlgebraicBundleCut/Open.lean) handles principal localizations. Finite dimension in form degree and finitely many nodes give a common denominator for all components of a cochain. Clearing denominators of cycles and primitives then computes localization on cohomology.
* [`Fiber.lean`](../PeriodAlgebraicBundleCut/Fiber.lean) specializes through the smooth slices and final principal open supplied by [`PeriodSpecializationEtale`](boundary.md#periodspecializationetale). The Cartesian map of diagrams identifies the final points with the original fiber. Absolute de Rham comparison on the resulting smooth affine diagram identifies the homology coordinates with integration. The Weyl action gives generic freeness for both the entire cohomology and the selected degree.
* The root packages the two bases and the base differential coordinates as `Ready`. Its `row` is a linear equivalence, including in rank zero.

Freeness and constant rank are obtained after shrinking. The result makes no such claim at the excluded points. Horizontality of this fiberwise identification is a separate question.

</details>

<a name="periodalgebraicbundlerealization"></a>

<details>
<summary>Gauss–Manin connections over a dense open subset · <code>PeriodAlgebraicBundleRealization</code></summary>

[Lean source](../PeriodAlgebraicBundleRealization.lean) · [Supporting files](../PeriodAlgebraicBundleRealization/)

`SharpPeriods.AlgebraicBundleRealization.verified` proves the closed proposition `Claims`. Start with a finite complex-weighted diagram `S` of smooth affine complex algebras over a finite-type integral complex algebra `K`. The diagram maps satisfy the two-step cancellation identities. Choose a cohomological degree `k`.

* `dense` constructs one nonzero base element. Over every principal open defined by a multiple, the base is standard smooth and a Cartesian diagram of smooth relative algebras has a `Ready` basis. The basis specializes to a basis of fiber cohomology. The `Ready.row` equivalences are given by integration against ordinary total singular homology.
* `Operator` transports the Gauss–Manin operators from the selected degree to the free module. The derivative in any algebraic direction is the coordinate expansion. The product rule and bracket law make `connection A` a flat connection.
* `Transfer` computes derivatives after a change of base coordinates by the Jacobian. `Coordinates.principal` realizes any fraction-field coordinate system, including its coordinate vector fields, on a smaller principal open.
* `arithmetic` proves global nilpotence for the free connection in every admissible generic coordinate system. After localization the integral Weyl criterion for the relative diagram applies anew. Its map into the field module takes the specialized basis to a spanning set and respects the vector fields. `FreeConnection.Arithmetic.global` gives the corresponding sheaf statement.

The cohomology, basis, and differential operators in these statements come from the relative Kähler diagram. The identities for analytic transport are separate from this construction.

</details>

<a name="periodalgebraicbundlecoherent"></a>

<details>
<summary>Gauss–Manin comparison on a smooth affine chart · <code>PeriodAlgebraicBundleCoherent</code></summary>

[Lean source](../PeriodAlgebraicBundleCoherent.lean) · [Supporting files](../PeriodAlgebraicBundleCoherent/)

`SharpPeriods.AlgebraicBundleCoherent.verified` proves the closed proposition
`Claims`. The input is a relatively smooth finite diagram of affine algebras
on a smooth coordinate chart. A `Model` includes a regular singular flat
algebraic bundle on a smooth target, a chart of that bundle with a map from
the base, and a comparison of transported diagram cycles with flat
covectors. It requires surjectivity on homology in degree `k+1` from the initial fiber to
the family over each path. No assumption of finite generation of the
relative cohomology on the whole chart is made.

* `Model.map` associates to each Kähler de Rham class the regular section
  with precisely its integrals. `Model.natural` identifies the comparison
  under Cartesian base change.
* `Model.iso` compares the two connections on principal opens where the
  Gauss–Manin construction supplies an explicit free basis. Rational
  full faithfulness for regular connections gives an algebraic
  isomorphism by duality.
* `Model.derivative` identifies the covariant derivative with the
  Gauss–Manin derivative, using the chain rule and generic freeness on
  every component.
* `Model.surjective` proves every regular section is represented on the
  entire chart. The ideal annihilating the cokernel contains a power of
  each generic denominator and is stable under differentiation. Its
  contraction to the polynomial coordinate ring is a nonzero
  differential ideal and therefore contains 1.

</details>

<a name="periodalgebraicbundlefaithful"></a>

<details>
<summary>The full comparison over a smooth coordinate chart · <code>PeriodAlgebraicBundleFaithful</code></summary>

[Lean source](../PeriodAlgebraicBundleFaithful.lean) · [Supporting files](../PeriodAlgebraicBundleFaithful/)

`SharpPeriods.AlgebraicBundleFaithful.verified` proves `Claims`.
For a relatively smooth diagram with a regular comparison model
in degree `k`, it gives the unique base-linear isomorphism from
relative Kähler de Rham cohomology to the sections of the model
defined by integration, including its differential equation.
`LocalModels` asks only for the existence of comparison models
in degrees below `k` near each maximal ideal of the base.
They may have different frames and need not be compatible.

* `Face.good` cuts by any function with one invertible partial derivative.
  It constructs a coframe on the cut and proves that the defining
  equation is a non-zero-divisor.
* `Chase.zero` and `no_torsion` show that surjectivity of specialization
  in the preceding degree kills torsion in the current degree.
* `ann_dense` uses generic freeness on every component. `faithful` chooses
  a maximal annihilator among nonzero classes with zero periods.
  It is prime. If powers of the derivatives of annihilating functions
  also annihilate the classes, this prime is a differential ideal,
  contrary to differential simplicity.
* `valid` proves that power condition by inverting each partial
  derivative and cutting. The induction hypothesis makes the comparison
  faithful on the cut in the preceding degree, so the surjectivity
  theorem of [`PeriodAlgebraicBundleCoherent`](#periodalgebraicbundlecoherent) lifts the classes there.
  `comparison` passes from simultaneous models to local models.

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

* For a relatively smooth diagram with a comparison of homology and
  its transport with the pair in all degrees, `near` and `models`
  construct the lower-degree models needed for faithfulness. They
  use finitely many bundle charts of the canonical realizations near
  each prime ideal. `chart`, `agrees`, and `derivative` give the
  base-linear integration isomorphism and its differential on a
  whole affine bundle chart.
* `smooth_region` derives relative smoothness of every intersection
  algebra from smoothness of the two scheme morphisms to the base.
  The argument uses the scheme lifting property of the intersection.
* `sections` and `period` identify the completed relative de Rham
  cohomology of any affine cover over the chart with its algebraic
  bundle sections. `faithful` and `unique` give the two directions
  separately. This application needs no extra diagram comparison.

</details>

## Finiteness and the arithmetic equations

[Direct image for holonomic modules](#periodalgebraicbundlepush) controls growth under integration. The [finite filtration argument](#periodalgebraicbundlegrid) passes arithmetic and comparison results from the rows to the total complex.

<a name="periodalgebraicbundlegrowth"></a>

<details>
<summary>Holonomic growth and direct image along one coordinate · <code>PeriodAlgebraicBundleGrowth</code></summary>

[Lean source](../PeriodAlgebraicBundleGrowth.lean) · [Supporting files](../PeriodAlgebraicBundleGrowth/)

The closed entry point is `SharpPeriods.AlgebraicBundleGrowth.verified : SharpPeriods.AlgebraicBundleGrowth.Claims`. A Weyl action consists of commuting coordinate multiplications and commuting differentiations with their usual cross commutators. `Weyl.Holonomic` uses the growth definition for n pairs of operators. There must be an exhaustive filtration by finite-dimensional spaces, with dimension at most C(k+1)ⁿ at level k and with each operator raising the level by at most one.

**Growth and direct image**

- `Bernstein` separates bounded products of operators on a finite level by taking commutators. On a filtration with nonzero level zero, level 4nk has dimension at least (k+1)ⁿ.
- `Weyl` applies this inequality to intervals in the lattice of stable subspaces. It gives the length bound C(1+4n)ⁿ and finite generation of every stable subspace.
- `Projection` constructs both cohomology spaces of the one-variable relative de Rham complex, the kernel and cokernel of differentiation. Independent coordinate powers on the kernel lower the degree of its growth by one. Averaging the rank-nullity inequalities on the interval from k to 2k+1 gives the same drop for the cokernel. Both cohomology spaces carry the operators in the remaining variables.

**Input and generic fiber**

- `FirstOrder` uses finite generation over a polynomial ring to obtain an explicit filtration by degree. A finite set of first-order operators raises degree by a common bounded amount.
- `Affine` uses Noether normalization and a bound on the Krull dimension. The latter follows for smooth coordinate rings from quasi-finiteness of the étale parameter map. For a finite module with the given flat connection, its coordinate operators are holonomic. This includes the structure sheaf.
- `Generic` bounds the size of every independent family by adjoining a cube of independent monomials. `Affine.generic` gives finite rank over the fraction field and `Affine.generated` gives finite generation by the algebraic coordinate derivations.

The only characteristic assumption in the direct-image argument is characteristic zero. This group constructs the algebraic cohomology for one projection. A geometric comparison with singular cohomology, integrality of a comparison lattice and regularity along curves are separate assertions.

</details>

<a name="periodalgebraicbundlepush"></a>

<details>
<summary>Holonomicity of the relative de Rham complex · <code>PeriodAlgebraicBundlePush</code></summary>

[Lean source](../PeriodAlgebraicBundlePush.lean) · [Supporting files](../PeriodAlgebraicBundlePush/)

The closed entry point is `SharpPeriods.AlgebraicBundlePush.verified : SharpPeriods.AlgebraicBundlePush.Claims`. For a holonomic Weyl module with n+r coordinate pairs over a field of characteristic zero, `Complex.deRham_holonomic` proves holonomicity of its relative de Rham cohomology for the projection dropping the first r coordinates. `Complex.direct` applies to any square-zero coefficient complex on which all coordinate pairs act by chain maps. It requires holonomicity only for the input cohomology.

**Exact sequences**

- `Symbols` constructs the good filtration generated by a finite family of vectors. The principal symbols commute on the associated graded spaces. Their finitely generated operator algebra is Noetherian.
- `Extension` compares the filtration induced on a stable subspace with any exhaustive filtration of it that respects the operators. The symbols lie inside a finitely generated module, so one common filtration shift suffices. The theorem `extension` proves holonomicity of the middle object of a sequence exact in the middle when the two outside objects are holonomic.

**Direct image**

`Complex` constructs the cone differential on pairs of vectors, its cycles and boundaries, and the remaining Weyl operators. It proves a short exact sequence with the cokernel of differentiation on the left and its kernel on the right. Applying the growth estimates to the two ends and extension closure in the middle proves the theorem for any number of variables.

The complex here uses the sum of all degrees and the ordered coordinate description of relative differential forms. For a finite algebraic module with flat connection and an étale parameter system, `Claims.affine` provides the algebraic input automatically. These are assertions about algebraic cohomology. Regularity at infinity and topological comparison require further arguments.

</details>

<a name="periodalgebraicbundleshear"></a>

<details>
<summary>Frobenius relations for polynomial graph modules · <code>PeriodAlgebraicBundleShear</code></summary>

[Lean source](../PeriodAlgebraicBundleShear.lean) · [Supporting files](../PeriodAlgebraicBundleShear/)

`SharpPeriods.AlgebraicBundleShear.verified` proves the closed proposition
`SharpPeriods.AlgebraicBundleShear.Claims`.

* `Conjugate.power` computes a prime power in a ring in which the prime
  vanishes. Successive commutators with the potential cancel all
  intermediate coefficients in the power expansion.
* `Conic.eliminate` first passes to a prime that preserves any proposed
  algebraically independent projection. A transcendence basis among the
  original coordinates bounds its size. Taking the ideal generated by
  homogeneous relations makes the conclusion homogeneous even for
  nonreduced quotients. `SpecializationCenter.Criterion.dependent` applies
  this to the ideal of Frobenius relations.
* `Phase` constructs the transformed Weyl action and identifies stable
  integral modules in the two coordinate systems. `Residue` computes the
  reduced operators and transports the arithmetic criterion. `Potential`
  treats arbitrary polynomial shears linear in normal momenta, and proves
  preservation of polynomial growth.
* `Delta` starts with polynomial coefficients and formal derivatives
  normal to a coordinate subspace. The local nilpotence of differentiation
  gives the initial integral relations. `Graph` transforms the subspace
  into the graph of any polynomial map. `Graph.normal_x`, `normal_d`,
  `tangent_x` and `tangent_d` give its operators explicitly.
  `Graph.criterion` and `Graph.holonomic` have no arithmetic or regularity
  hypothesis on the map.

These modules handle polynomial changes of variables and initial graph
modules. Preservation under coordinate direct images is a separate step.

</details>

<a name="periodalgebraicbundlenode"></a>

<details>
<summary>Arithmetic origin of an ordinary affine node · <code>PeriodAlgebraicBundleNode</code></summary>

[Lean source](../PeriodAlgebraicBundleNode.lean) · [Supporting files](../PeriodAlgebraicBundleNode/)

`SharpPeriods.AlgebraicBundleNode.verified` proves the closed proposition
`SharpPeriods.AlgebraicBundleNode.Claims`.

* `Images` iterates integration and restriction along distinct Weyl
  coordinates. Applying this to a Jacobian residue produces a
  differential submodule of the chart ring with polynomial growth
  and the integral Frobenius criterion.
* `Model` adds the relative directions one by one. The map from
  the new terms to actual alternating forms is injective and
  commutes with the differential, the base coordinates and the
  horizontal fields. Clearing a polynomial denominator on the base
  puts any relative form in the image.
* `Comparison` takes a linear quotient of the closed forms that
  annihilates boundaries and carries the coefficientwise horizontal
  derivative into the given connection. Multiplication by a
  denominator on the base preserves closedness. Consequently the
  map on cohomology generates the quotient over the function field.
  `generic` constructs that generating horizontal map from an
  arithmetic Weyl module over the complex numbers. `arithmetic`
  proves global nilpotence in every basis.

The node can be any ordinary smooth affine presentation over a finite
extension of the complex rational function field. No projectivity
or regularity test is required. The comparison proved here is with
actual algebraic forms and their horizontal quotient. Identifying
the resulting classes with ordinary singular cohomology is a
separate problem.

</details>

<a name="periodalgebraicbundlegrid"></a>

<details>
<summary>Arithmetic descent and cohomological comparison · <code>PeriodAlgebraicBundleGrid</code></summary>

[Lean source](../PeriodAlgebraicBundleGrid.lean) · [Supporting files](../PeriodAlgebraicBundleGrid/)

`SharpPeriods.AlgebraicBundleGrid.verified` proves the two assertions in `Claims` for finite filtrations. A `Layers` object presents a complex as a finite list of rows whose differential is triangular. Each diagonal differential can be rescaled by a prescribed nonzero complex number.

* [`Descent.lean`](../PeriodAlgebraicBundleGrid/Descent.lean) proves that successive quotients of the filtration on cohomology are subquotients of row cohomology. The proof works with a linear relation whose two projections describe the graded class and its representatives in the row. Lifting supported cycles shows the relation respects the base coordinates and the Gauss–Manin operators. Weyl holonomicity and the integral center criterion then pass through the filtration.
* [`Assembly.lean`](../PeriodAlgebraicBundleGrid/Assembly.lean) proves comparison by applying the same filtration to the mapping cone. It also constructs the Gauss–Manin family of a finite filtered complex. `arrows` verifies the required compatibility when the incidence maps commute with projection, scalar action and exterior multiplication, and adjacent rows have opposite signs.

The hypotheses concern the individual rows and the incidence maps. No degeneration of a spectral sequence or splitting of the filtration on cohomology is required.

</details>

<a name="periodalgebraicbundlesaturated"></a>

<details>
<summary>Base change in finite filtrations · <code>PeriodAlgebraicBundleSaturated</code></summary>

[Lean source](../PeriodAlgebraicBundleSaturated.lean) · [Supporting files](../PeriodAlgebraicBundleSaturated/)

`SharpPeriods.AlgebraicBundleSaturated.verified` proves `Claims`. These are algebraic results about complexes with commuting scalar actions. The hypotheses concern only the individual rows.

- `Data.Test` asserts that the induced map identifies cohomology after scalar extension to the given common ring on both sides. `Data.away` identifies this test for a principal open with the two assertions that every class lifts after clearing a denominator and every class restricting to zero is killed by a power of the denominator.
- `Data.cube` transfers this property through two commutative Mayer–Vietoris squares under flat scalar extension. `Grouped.Agrees.localized` proves the same for a finite ordered filtration. The connecting maps and cone maps are linear over the base.
- `Grouped.finite` transfers generic finiteness through a finite filtration. `Data.basis` supplies independent global classes which span after multiplication by powers of one fixed nonzero base element. This does not require finite generation before localization.

</details>

## Extension from coordinate lines

The [extension criterion](#periodalgebraicbundleapproach) uses limits along lines to obtain regular sections. Read [the homological degree test](#periodalgebraicbundleaxial) for the hypotheses on neighboring degrees that justify taking those limits.

<a name="periodalgebraicbundleline"></a>

<details>
<summary>Algebraic base change along a line · <code>PeriodAlgebraicBundleLine</code></summary>

[Lean source](../PeriodAlgebraicBundleLine.lean) · [Supporting files](../PeriodAlgebraicBundleLine/)

The closed statement is `SharpPeriods.AlgebraicBundleLine.Claims`, proved by `verified`.

A sheet consists of polynomial equations on finitely many generators of an affine algebra and coordinate polynomials that complete the equations to a square Jacobian with invertible determinant. There is a commuting dual derivation frame. A solution of the equations gives an actual rational point of the algebra. `Sheet.ofSmooth` constructs these data from an ordinary smooth presentation. `Sheet.fiber` and `Sheet.away` preserve the structure under slicing by a coordinate and localization at an arbitrary element. `nonzerodiv` proves that a coordinate minus a scalar is regular, by stabilizing the annihilators of its powers and differentiating.

For a chosen coordinate, `Forms.vertical` is the ordinary relative de Rham complex with all exterior degrees together. Its Weyl operators are multiplication by the coordinate and coefficientwise differentiation in its dual direction. `Forms.split_bijective` identifies absolute cohomology with the cohomology of the cone of this derivative. `Sheet.projection` transfers holonomicity and the integral polynomial criterion through all the other directions.

`Line.exists_frame` gives free polynomial generators off one nonzero polynomial. `Sheet.exact` identifies the quotient complex by a translated coordinate with the complex of the actual fiber. The coordinate stays injective on cohomology at any scalar where the exceptional polynomial is nonzero. `Sheet.basis_apply` identifies the resulting fiber basis as the restrictions of fixed relative classes. No smoothness or freeness of relative cohomology is assumed.

`rays` independently constructs two open contractible cuts of any finitely punctured complex plane. Their intersection has one more contractible strip than there are punctures. `Cut.separate` places a puncture strictly between the rotated real coordinates of each pair of samples.

These results are algebraic base change and a topological construction for comparison. This module does not identify algebraic classes with Betti cohomology.

</details>

<a name="periodalgebraicbundlelimits"></a>

<details>
<summary>Limits of transported fiber integrals · <code>PeriodAlgebraicBundleLimits</code></summary>

[Lean source](../PeriodAlgebraicBundleLimits.lean) · [Supporting files](../PeriodAlgebraicBundleLimits/)

Import `PeriodAlgebraicBundleLimits`. The statements are in
`SharpPeriods.AlgebraicBundleLimits`. The closed proposition `Claims`
and proof `verified` give the continuity criterion `continuity`.

A path with a continuous time coordinate can be split at any time into
two consecutive segments. The hypotheses require that tame cochains
compute ordinary cohomology on each segment, that the initial fiber
surjects onto the homology over the full path, and that the cycle
follows parallel transport. They also ask for truncations of the
differential of an inhomogeneous cochain. These cocycles equal the
differential on the first segment, vanish on the second segment and
on the initial fiber, and converge to zero on each simplex as the
splitting point tends to zero.

`Tests` develops duality for functionals which read finitely many
coordinates of a product. Each Betti class can be tested this way
even after passing from ordinary to tame cochains. `Restrictions`
shows that the difference of two fiber evaluations across a path is
one fixed finite functional of the differential. The initial fiber
detects all degrees of the path cohomology. Consequently each
truncation has a primitive. Splitting the path shows that the
difference of the evaluations on the first segment equals the fixed
finite functional of the truncation on the full path. Pointwise
convergence therefore suffices for the limit at the initial fiber.

</details>

<a name="periodalgebraicbundletruncation"></a>

<details>
<summary>Limits of relative Kähler integrals on coordinate lines · <code>PeriodAlgebraicBundleTruncation</code></summary>

[Lean source](../PeriodAlgebraicBundleTruncation.lean) · [Supporting files](../PeriodAlgebraicBundleTruncation/)

Import `PeriodAlgebraicBundleTruncation`. The statements are in
`SharpPeriods.AlgebraicBundleTruncation`. The closed proposition `Claims`
and proof `verified` give the main theorem `limit`.

A finite diagram has affine degreewise rings over a parameter algebra
equipped with a differential coordinate frame. Its absolute differential
forms project onto its relative forms. For any absolute lift of a relative
cocycle, the fiber pairings of a parallel family of cycles tend to their
initial value on a compact straight segment in the coordinates. The
hypotheses on the segment ask that tame cochains suffice over its pieces
and that the initial fiber surject onto its total homology. They require
neither a uniform bound on the representatives of the cycles nor smoothness
of the diagram terms.

`Portions` applies dominated convergence to polynomial approximations
of a step function. `Levels` verifies the required absence of atoms.
On a tame simplex, equality at a fixed time persists locally almost
everywhere on the level set. Consequently the horizontal factor of the
differential of the lift vanishes there. `Weights` shows that multiplying
this differential by any algebraic parameter function gives a closed
singular cochain on the segment. A second horizontal factor pairs to zero
because the base derivatives are proportional on this locus. The root
constructs the actual truncated cocycles by taking limits on each simplex
and applies `AlgebraicBundleLimits.continuity`.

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

[Lean source](../PeriodAlgebraicBundleExtension.lean)

Import `PeriodAlgebraicBundleExtension`. The statements are in
`SharpPeriods.AlgebraicBundleExtension`. The closed proposition `Claims`
and proof `verified` give the main theorem `extend`.

On the complex points of a smooth affine scheme with an étale coordinate
frame, suppose that a scalar function is generically regular on every
component. At every point and along each coordinate axis, suppose that
the function tends to its value at that point along some sequence of
nonzero coordinate displacements tending to zero. Then the function is
the evaluation of a unique element of the coordinate ring.

The hypothesis `DenseRegular` tests the ideal of all denominators against
every nonzero ring element. The lemma `localized` produces denominators
from a regular function on a principal open. The theorem `principal`
uses the finite reduced generic fiber to obtain a single nonzero
polynomial denominator. The proof of `remove` successively divides out
its irreducible factors. Their inverse images are reduced by étaleness.
The extremal case in which a function could be supported on a proper
coordinate hypersurface is ruled out by `cancel`. The axial limits
make its support ideal stable under every coordinate derivative.

</details>

<a name="periodalgebraicbundleapproach"></a>

<details>
<summary>From limits on a line to sections on an affine chart · <code>PeriodAlgebraicBundleApproach</code></summary>

[Lean source](../PeriodAlgebraicBundleApproach.lean) · [Supporting files](../PeriodAlgebraicBundleApproach/)

Import `PeriodAlgebraicBundleApproach`. The closed proposition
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

`Segments` constructs arbitrarily small compact linear segments in
the étale coordinates and proves tame comparison on the inverse
images of their pieces. The deformation of an initial basis stays
nonsingular near the initial point. Solving the resulting finite
linear system along a segment gives the axial limits needed for
algebraic pole removal.

</details>

## Singular diagrams and completed classes

The [completed Čech complex](#periodalgebraicbundlecompleted) represents classes on a singular pair. Track a class through a smooth affine resolution and check how its covariant derivative is computed on a representative of the [original diagram](#periodalgebraicbundlecovariant).

<a name="periodalgebraicbundlecech"></a>

<details>
<summary>Actual Čech pairs and the weighted diagram pairing · <code>PeriodAlgebraicBundleCech</code></summary>

[Lean source](../PeriodAlgebraicBundleCech.lean) · [Supporting files](../PeriodAlgebraicBundleCech/)

For a family of pairs over an affine base, the coordinate rings of the intersections define `diagram`. The signs and cancellation come from ordinary ordered Čech restrictions, including the relative vertex. The Hartshorne class restricts along the polynomial ambient presentation to the intersection rings. At these rings the defining ideal is zero, so first jets determine ordinary relative forms uniquely. Differentiation uses a lift one order higher. `class_eq` identifies the resulting graded Kähler class independently of the cochain representative.

`Display` identifies the character and Euclidean chart models on fibers and over paths. `linear` augments the chart chains and identifies the Betti groups with those of the actual scheme pair. `link` intertwines transport in both directions. `Compare.represents` gives an ordinary singular cochain representative equal to integration on every selected simplex. `Form.same` verifies equality of the two integrands almost everywhere, including the relative tangent readings. The final equality `period` holds on every fiber without a smoothness hypothesis on the terms.

`Move.covers` proves endpoint surjectivity for arbitrary locally trivial topological families of pairs by successively moving a cutoff on the path. Stable integral homology gives the same surjectivity. The result passes through arbitrary base change, the Čech augmentation, and the chart identifications.

For any affine test scheme of a geometric pair, `patch`, `value` and `paths` supply the actual homology comparison, its integration formula and the path surjectivity required by the extension theorem. `SharpPeriods.AlgebraicBundleCech.verified` proves the closed proposition `SharpPeriods.AlgebraicBundleCech.Claims`.

</details>

<a name="periodalgebraicbundlecompleted"></a>

<details>
<summary>Graded cohomology of a completed Čech pair · <code>PeriodAlgebraicBundleCompleted</code></summary>

[Lean source](../PeriodAlgebraicBundleCompleted.lean) · [Supporting files](../PeriodAlgebraicBundleCompleted/)

`SharpPeriods.AlgebraicBundleCompleted.verified` splits the cohomology of each total degree into and out of the ungraded total complex. The construction uses the signed Čech differential and the relative exterior derivative of the completed forms.

`grouped` orders the intersections and compensates for the signs on the rows. `away` restricts a localization theorem to any individual degree. `Slice.basis` shows that a basis specializes across an exact principal cut if the ungraded group is free. `Slice.torsion` removes torsion by the cutting function in one degree from surjectivity of the restrictions in lower degrees, without a freeness assumption.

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

In each degree the total relative Kähler cohomology of this diagram is canonically isomorphic to the global algebraic sections of **every** regular algebraic realization of the relative Betti direct image on the stratum. There is at least one arithmetic realization. The isomorphism is uniquely characterized by its periods on all actual fibers. It intertwines Gauss–Manin differentiation along an algebraic coordinate frame. The assertion concerns the whole constructed stratum. It also applies on a previously chosen chart when the hypercover has smooth relative terms and homologically stable nodes there, with no freeness hypothesis on total cohomology.

- [Chart](../PeriodAlgebraicBundleHypercover/Chart.lean) proves the isomorphism on an entire stable smooth chart. Only the truncated range of relative homology comparisons is needed.
- [Sections](../PeriodAlgebraicBundleHypercover/Sections.lean) compares all algebraic global sections, using the free direct image model, comparison of regular systems and uniqueness by complex-point evaluation.
- [Partition](../PeriodAlgebraicBundleHypercover/Partition.lean) constructs simultaneous relative bases on a principal restriction of any chosen hypercover and then uses Noetherian induction.
- [The theorem](../PeriodAlgebraicBundleHypercover.lean) packages the unconditional and whole-chart conclusions in `verified : Claims`.

The source in this isomorphism is the total relative cohomology of the smooth hypercover. For completed forms on the original singular presentation, see [the image, kernel and derivative results](#periodalgebraicbundlecovariant).

</details>

<a name="periodalgebraicbundleorigin"></a>

<details>
<summary>Algebraizing diagram classes in a regular realization · <code>PeriodAlgebraicBundleOrigin</code></summary>

[Lean source](../PeriodAlgebraicBundleOrigin.lean) · [Supporting files](../PeriodAlgebraicBundleOrigin/)

A class of the finite weighted diagram may be represented, generically, by a class of another diagram with smooth absolute terms. `Origin` records this replacement by a linear homology identification, its backward compatibility with transport, and equality of the two integration pairings. `smooth` takes the same diagram whenever its terms are already smooth.

`Bond` compares the cycles with the dual of an algebraic connection in a chart. Only horizontal sections are required to induce parallel families of cycles. `bond` constructs this identification from a geometric comparison. The chart coordinates may be pulled back by any algebra homomorphism. No algebraicity or definability of the fiberwise comparison map is assumed.

On a locus admitting a basis of relative cohomology, `Bond.iso` identifies local horizontal frames by the initial value theorem and differentiation under transport. Arithmeticity of Gauss–Manin and regular singularities of the given connection make the inverse transpose algebraic. `Bond.generic` gives simultaneous denominators for the coefficients of the transported class.

For a smooth parameter ring with differential coordinates, `Bond.extend` gives a unique regular section over the entire affine parameter space. Its assumptions are that every integral principal restriction of the class admits an `Origin` and that inclusion from the initial fiber surjects onto the homology over each path. The proof finds an integral principal open on every component, clears the resulting denominators, and uses the one-sided limits of the integration pairing to remove poles. This does not require the base to be integral or the nodes to be smooth over the base. `smooth_class` verifies the first hypothesis for relatively smooth terms.

The closed proposition `SharpPeriods.AlgebraicBundleOrigin.Claims` includes both the generic and entire affine conclusions. Its proof is `SharpPeriods.AlgebraicBundleOrigin.verified`.

</details>

<a name="periodalgebraicbundlehorizontal"></a>

<details>
<summary>Singular diagrams and the connection · <code>PeriodAlgebraicBundleHorizontal</code></summary>

[Lean source](../PeriodAlgebraicBundleHorizontal.lean) · [Supporting files](../PeriodAlgebraicBundleHorizontal/)

The comparison on a smooth parameter chart sends a relative Kähler cocycle to the regular coordinates of its period functional. In a singular diagram a relative cocycle need not have a Gauss–Manin derivative in the ordinary Kähler complex. Whenever absolute cochains describe the derivative, `SharpPeriods.AlgebraicBundleHorizontal.derivative` proves the corresponding covariant derivative identity on the entire chart. Such cochains exist for the reduction of any intrinsic completed class by `AlgebraicBundleWitness.intrinsic`.

On an integral parameter chart, `detects` describes the kernel simultaneously for every class. Pick any simultaneous smooth affine resolution truncated at least two levels beyond the degree. A single dense principal open has smooth relative terms and a free total cohomology basis. The augmented relative class on this open uniquely determines the regular section. Two original classes give the same section exactly when their augmentations agree. The proof uses the actual ordinary singular homology comparison of the resolution.

- [Pull](../PeriodAlgebraicBundleHorizontal/Pull.lean) transports absolute witnesses through parameter localization and resolution augmentation. The latter proof uses both the face weights and the vertical signs.
- [Comparison](../PeriodAlgebraicBundleHorizontal/Comparison.lean) constructs the open, compares periods there and differentiates in a free smooth model.
- [The theorem](../PeriodAlgebraicBundleHorizontal.lean) descends the differential identity to the entire smooth base and packages both results in `verified : Claims`.

This does not assert that ordinary relative Kähler cohomology on a singular diagram commutes with base change or recovers all Betti classes.

</details>

<a name="periodalgebraicbundleclosed"></a>

<details>
<summary>Completed classes on a smooth affine stratum · <code>PeriodAlgebraicBundleClosed</code></summary>

[Lean source](../PeriodAlgebraicBundleClosed.lean) · [Supporting files](../PeriodAlgebraicBundleClosed/)

`SharpPeriods.AlgebraicBundleClosed.verified` identifies the completed relative Čech cohomology of a singular diagram with any regular algebraic model of its Betti cohomology. It gives a unique linear equivalence on the whole chart, preserving the period evaluation and the covariant derivative in every direction. The base must be smooth with a coframe. The hypotheses include `AlgebraicBundleEnvelope.Piecewise`, a model in the degree under study and local models in lower degrees.

`free` first compares a frame on a dense open. `surjective` extends surjectivity by using the projective, connection-stable image. `ann_dense` and `step` prove injectivity by specialization in lower degrees. The proof ends on the original chart and does not delete an exceptional locus. The scheme-level application in [`PeriodAlgebraicBundleIntersections`](#periodalgebraicbundleintersections) constructs the local models automatically.

</details>

<a name="periodalgebraicbundlecovariant"></a>

<details>
<summary>The completed relative class and its covariant derivative · <code>PeriodAlgebraicBundleCovariant</code></summary>

[Lean source](../PeriodAlgebraicBundleCovariant.lean) · [Supporting files](../PeriodAlgebraicBundleCovariant/)

Fix an arbitrary algebraic pair on a smooth homologically stable stratum and a regular algebraic realization of its Betti direct image. Fix a connection chart and **any** intrinsic affine-cover presentation over that chart. `SharpPeriods.AlgebraicBundleCovariant.comparison` constructs a unique linear map from the completed relative de Rham cohomology into the sections of the realization. Its evaluations are exactly the intrinsic periods on every fiber. It intertwines the algebraic Gauss–Manin connection for every vector field and therefore also the full left action of algebraic differential operators.

The image and cokernel are finite projective on the chart. There is an algebraic linear splitting, with no claim that the splitting preserves the connection. The canonical isomorphism from cohomology modulo the kernel onto the image **does** preserve the connection. Where both members of the pair are smooth over the stratum the comparison itself is an isomorphism.

- [Operators](../PeriodAlgebraicBundleCovariant/Operators.lean) uses absolute witnesses from the completed Čech cochains and the singular-diagram differential identity. Scalar extension of the coordinate identities gives the formula for arbitrary algebraic vector fields.
- [Image](../PeriodAlgebraicBundleCovariant/Image.lean) constructs the submodule and quotient connections, proves projectivity and splitting, and describes the comparison at every germ of an intrinsic section. On an integral chart, `criterion` tests equality with any prescribed algebraic section by one cohomological equation on a dense smooth resolution. The same open tests every class and every section.
- [The main statements](../PeriodAlgebraicBundleCovariant.lean) include a closed package `verified : Claims` for arbitrary singular pairs, the smooth isomorphism, and the resolution tests for the image and kernel.

The construction imposes no smoothness, coherence or base-change assumption on the completed relative cohomology of a singular pair. The direct-summand conclusion concerns its image in the regular realization.

</details>

## Geometric criteria for a perfect pairing

Read the [support condition](#periodalgebraicbundlesupport) on the defining ideals. Unions and contractions supply examples, including weighted cones. The [local atlas criterion](#periodalgebraicbundlesupportedatlas) applies the tests to intersections over the base.

<a name="periodalgebraicbundlesupport"></a>

<details>
<summary>A perfect pairing for completed Čech cohomology · <code>PeriodAlgebraicBundleSupport</code></summary>

[Lean source](../PeriodAlgebraicBundleSupport.lean)

`SharpPeriods.AlgebraicBundleSupport.verified` asserts that integration identifies the completed algebraic cohomology of a compatible polynomial presentation with the complex dual of singular diagram homology, in each degree. The base is a point. No smoothness of the diagram algebras is imposed. The defining ideals of the presentation must satisfy `AlgebraicBundleMotion.Supported`, which permits closed unions and contractions as well as smooth supports.

The map `descend` restricts the formal cochains to ordinary Kähler forms in the coordinate algebras. `perfect_term` compares their integrals with completed integration on the corresponding closed support. `perfect` uses the filtration by ordered intersections and the comparison between semialgebraic and ordinary singular cochains. The final step projects both complexes to one degree. It does not claim a comparison theorem for the ordinary Kähler complex of a singular scheme.

</details>

<a name="periodalgebraicbundleunion"></a>

<details>
<summary>Hartshorne comparison for closed unions · <code>PeriodAlgebraicBundleUnion</code></summary>

[Lean source](../PeriodAlgebraicBundleUnion.lean) · [Supporting files](../PeriodAlgebraicBundleUnion/)

`SharpPeriods.AlgebraicBundleUnion.verified` proves `Claims`. In a smooth affine complex ambient scheme, integration from the ideal-adically completed algebraic de Rham complex is an isomorphism on cohomology of the singular closed support, if it is a finite union of closed pieces with smooth reduced intersections. The ambient complex and the forms may be chosen in any smooth affine embedding. The more general inductive criterion `Pieces` allows further decompositions of the intersections.

The theorem uses the ordinary comparison with tame singular cochains from [`PeriodCochains`](#periodcochains). `Absolute.computes` evaluates the comparison on an arbitrary tame simplex with any order-one lift of the form. `Absolute.natural` proves functoriality for algebra maps preserving support.

- `mayer` proves the closed-cover analogue of Mayer–Vietoris on tame cochains. A simultaneous triangulation gives open neighborhoods of the two pieces and their overlap. Each inclusion is a homotopy equivalence.
- `Formal.mayer` proves Mayer–Vietoris for completed relative forms over a ring. `Formal.thick` gives nilpotent invariance and `Formal.smooth` gives formal-to-ordinary comparison for smooth quotients.
- `assemble` converts finite covers into instances of the inductive criterion. `Absolute.comparison` proves the comparison through compatible Mayer–Vietoris squares.

This root proves the absolute comparison, with no requirement that the pieces meet transversely. It does not assert such a decomposition for every singular variety.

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

`homogeneous` constructs cone pairs over any such base pair from
compatible equations of positive weighted degree. All variable weights
are positive. The equations may define singular or nonreduced schemes.
`Cone.equivalence` is the isomorphism on intrinsic cohomology induced
by the projection, `Cone.horizontal` gives its compatibility with
all base derivations, and `Cone.inverse` identifies its inverse for
any section. `Cylinder.invariant` compares arbitrary specializations
of algebraic homotopies in finitely many parameters.

**Testing a finite family of classes**

Within `Detection`, the test maps are horizontal and their targets
have `Mixed.Origin`. On any finite-dimensional subsystem, `joint`
realizes their common kernel by a single test. The incoming images of
geometric origin span `generated`. The ambient space can be infinite.
`criterion` says that the subsystem has geometric origin exactly when
its intersection with the common kernel lies in this span.

`Model` starts with projective diagrams and complements. The closure
rules include quotients, subspaces, pairs and Mayer–Vietoris. Applied
to a square of pairs, `Model.descent` needs only injectivity on the
relative groups. `vanishing` and `images` use actual algebraic
morphisms to and from these models. The inclusion of the former in
the latter is invariant under deformation retractions and contraction
of cones.

`graphs` only requires the inclusion on the span of the given
independent sections. `pair_graphs` and `union_graphs` separate
the tests on the ambient parts from the boundary classes.
`partial_boundary` and `partial_overlap` allow testing just the
boundary classes needed in the given span. With `unrestricted`
these give definability in the analytic language on semialgebraic cuts.

These criteria do not establish that an arbitrary singular algebraic
family admits sufficiently many geometric pullbacks, or that a given
modification induces cohomological excision.

</details>

<a name="periodalgebraicbundlemotion"></a>

<details>
<summary>Formal and topological contractions · <code>PeriodAlgebraicBundleMotion</code></summary>

[Lean source](../PeriodAlgebraicBundleMotion.lean)

`SharpPeriods.AlgebraicBundleMotion.Contraction K I J` gives the ideal inclusion for a smaller closed locus, and a family of algebra endomorphisms over the base. Each endomorphism preserves both ideals. The family joins the identity to a map into the smaller locus. Every element moves by a finite linear combination with continuously differentiable complex coefficients.

`Contraction.equivalence` proves bijectivity on completed relative cohomology by Cartan homotopy. `Contraction.equiv` gives the homotopy equivalence of complex point spaces. The maps respect the original inclusion.

`Supported K I` allows smooth quotients, radical replacement, unions with supported intersections, and contraction to supported closed subsets. `present` lifts the criterion through any surjective polynomial presentation. `persists` handles a change of coefficient ring. `localize` and `finite` concern localization of cohomology and generic finiteness under their respective finiteness and smoothness hypotheses. `verified` includes absolute Hartshorne comparison over ℂ with the original support. The relative sheaf result is in [`PeriodAlgebraicBundleSupportedAtlas`](#periodalgebraicbundlesupportedatlas).

</details>

<a name="periodalgebraicbundlecone"></a>

<details>
<summary>Weighted homogeneous equations · <code>PeriodAlgebraicBundleCone</code></summary>

[Lean source](../PeriodAlgebraicBundleCone.lean)

`SharpPeriods.AlgebraicBundleCone.verified` puts affine families of weighted cones in the class `AlgebraicBundleMotion.Supported`. Positive weights and an ideal generated by equations of positive weighted degree suffice. Coefficients may vary in the base ring. With weights allowed to vanish, homogeneous generation suffices if the ideal of the locus cut out by the strictly positive variables is itself supported.

`scaling` proves the polynomial substitution identity. `contraction` descends dilation to the quotient, and `at_center` identifies the smooth quotient at the origin for positive weights. These are algebraic statements on the original family. For the comparison with the Betti direct image and variants allowing more general coefficient algebras, see [`PeriodAlgebraicBundleSupportedAffine`](#periodalgebraicbundlesupportedaffine) and [`PeriodAlgebraicBundleTower`](#periodalgebraicbundletower).

</details>

<a name="periodalgebraicbundletower"></a>

<details>
<summary>Iterated cones over varying centers · <code>PeriodAlgebraicBundleTower</code></summary>

[Lean source](../PeriodAlgebraicBundleTower.lean)

`SharpPeriods.AlgebraicBundleTower.verified` applies to affine pairs whose source and marking independently admit descriptions as weighted cones over supported centers. For either algebra, `OverCenter` gives a coefficient algebra over the base, a presentation by positively weighted variables and an ideal generated by homogeneous equations of positive weighted degree. The center can for example be smooth over the base, a union with smooth intersections, or another cone. The marking inclusion need not intertwine the cone scalings.

`Retraction.support` lifts the inductive support criterion from the center by concatenating each of its contractions with the motion on the larger algebra. Smooth transition functions preserve the continuously differentiable coefficient condition. `build` uses weighted dilation and evaluation at the origin. `step` allows further iterations, with parameters and weights chosen afresh at each step.

For finite type algebras the partition conclusion is unconditional for this class of pairs. It gives the isomorphism on the **restricted families** on a single frontier partition, in every degree. The original-family conclusion assumes a smooth base and homological stability over that base. Both are isomorphisms of left algebraic D-modules, uniquely characterized by period evaluation, for any regular realization.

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

`terms` tensors its coordinate rings and arrows. `extend` gives compatible generators and `ideal` computes the defining ideal of each new polynomial presentation, even under nonflat changes of base. `agrees` proves that restriction of classes to the diagram commutes with the extended presentation.

`slice` proves the principal short exact sequence without a smoothness condition on the support. `degree` handles localization when the supports satisfy the recursive condition `AlgebraicBundleMotion.Supported` involving closed unions and contractions.

</details>

<a name="periodalgebraicbundlerestrictionbasis"></a>

<details>
<summary>Specialization of completed cohomology · <code>PeriodAlgebraicBundleRestrictionBasis</code></summary>

[Lean source](../PeriodAlgebraicBundleRestrictionBasis.lean)

`SharpPeriods.AlgebraicBundleRestrictionBasis.verified` constructs a generic principal open with an algebraic frame of completed Čech cohomology on a smooth integral base with a coframe. On a smooth base where total cohomology is free, any given frame in an individual degree yields bijective Betti period rows at every complex point. The assertion applies under the hypothesis `AlgebraicBundleEnvelope.Piecewise` on supported intersections, allowing unions and contractions.

`Special` records a Cartesian specialization of the diagram and a compatible basis of the completed complex at the point. `sequence` specializes along regular principal cuts and a final localization. `Special.bijective` uses the perfect period pairing over the point and naturality of integration.

</details>

<a name="periodalgebraicbundlesupportedaffine"></a>

<details>
<summary>A pair specified by a ring and an ideal · <code>PeriodAlgebraicBundleSupportedAffine</code></summary>

[Lean source](../PeriodAlgebraicBundleSupportedAffine.lean)

Let `K` and `R` be finite type complex algebras with a compatible K-algebra structure on R. Take the actual morphism of spectra and the closed subscheme given by an ideal `I` of R.

`SharpPeriods.AlgebraicBundleSupportedAffine.verified` needs only the zero-ideal support condition on R and on the quotient by I for its atlas statement. `good` uses the kernel and surjectivity of the two coordinate ring maps in the one-open Čech cover. When the base is smooth and the relative Betti family is homologically stable, `comparison` identifies the intrinsic relative D-module with every regular algebraic realization by integration on the **original pair**. The choice of degree is arbitrary. [`PeriodAlgebraicBundleSupportedPull`](#periodalgebraicbundlesupportedpull) removes the base smoothness and stability assumptions by passing to strata.

</details>

<a name="periodalgebraicbundlesupportedatlas"></a>

<details>
<summary>Local affine criteria for the original family · <code>PeriodAlgebraicBundleSupportedAtlas</code></summary>

[Lean source](../PeriodAlgebraicBundleSupportedAtlas.lean)

`SharpPeriods.AlgebraicBundleSupportedAtlas.Around p i` asks for one suitable atlas on some affine neighborhood of each scheme point of the base. In this atlas the coordinate ring of each nonempty Čech intersection and each intersection with the closed marking must satisfy `AlgebraicBundleMotion.Supported` at the zero ideal. No compatible contraction of the entire diagram is required.

`Cartesian.good` derives the affine algebra pushouts from actual Cartesian scheme squares. `admits` uses the inverse images of the chosen cover for a change of affine base patch. `chart` gives bijectivity on a chart equipped with a frame.

`verified` proves that, on a smooth base where the relative Betti family is homologically stable, integration induces a unique isomorphism of left algebraic D-modules from the intrinsic completed relative sheaf to any regular algebraic realization. The morphism to the base must be separated and locally of finite type. Finiteness of the total space over ℂ and the closed marking are carried by `GeometricPeriods.Pair`. The conclusion is on the **original family on the entire specified base**. For a partition of a base that may fail stability, see [`PeriodAlgebraicBundleSupportedPull`](#periodalgebraicbundlesupportedpull).

</details>

<a name="periodalgebraicbundlesupportedpull"></a>

<details>
<summary>A single partition in every degree · <code>PeriodAlgebraicBundleSupportedPull</code></summary>

[Lean source](../PeriodAlgebraicBundleSupportedPull.lean)

`SharpPeriods.AlgebraicBundleSupportedPull.verified` proves that a locally supported affine atlas survives arbitrary base change to a locally finite type complex scheme. `Step` describes Cartesian schemes for the total space and the closed marking with a commuting map of pairs. `Step.diagram` and `Step.around` work with affine opens chosen independently on the two bases.

For a finite type complex pair and parameter scheme, assume that the projection is separated and locally of finite type and that the local support criterion of [`PeriodAlgebraicBundleSupportedAtlas`](#periodalgebraicbundlesupportedatlas) holds. Then `stratified` gives one finite frontier partition of the base by smooth algebraic pieces. In every degree on each piece, integration gives the unique D-module isomorphism from the intrinsic relative cohomology sheaf to every regular realization of the Betti direct image. `affineStrata` takes its hypotheses directly on the two coordinate rings.

This partition result constructs the relative de Rham sheaf **after restricting the family**. It makes no claim that taking the original relative complex and tensoring its cohomology with the functions on a stratum gives that sheaf. If the original smooth base already has homological stability, `computes` gives the comparison on the **entire original family**.

</details>

## The intrinsic sheaf and the regular realization

[Realizing each intrinsic class](#periodalgebraicbundleclasses) gives its value on every relative cycle. To obtain an isomorphism on the whole sheaf, look for extra geometry such as [smooth intersections](#periodalgebraicbundleintersections).

<a name="periodalgebraicbundleclasses"></a>

<details>
<summary>Intrinsic classes in a geometric Gauss–Manin bundle · <code>PeriodAlgebraicBundleClasses</code></summary>

[Lean source](../PeriodAlgebraicBundleClasses.lean) · [Supporting files](../PeriodAlgebraicBundleClasses/)

Let `P` be a separated family of pairs on a smooth stratum with stable relative Betti comparison. The total space and marking may be singular. For an arbitrary Zariski open and an arbitrary section of the sheaf of intrinsic Hartshorne classes, `realizes` produces the unique algebraic bundle section of any regular-singular realization whose period agrees at every complex point and on every relative Betti cycle. `canonical` gives this conclusion for the [constructed Gauss–Manin bundle](periods.md#periodgeometricglobal) at any shift.

The proof uses [resolution of finite weighted diagrams](#perioddiagramstack), [algebraization and pole removal](#periodalgebraicbundleorigin), and [comparison with actual Čech pairs](#periodalgebraicbundlecech). It works on small connection charts inside the affine opens where the germ is represented. The section then glues over the original open. No compactness or affineness of this open is required.

`comparison` gives the unique map of sheaves of sets having that evaluation rule. `Realizes.restrict` and `Realizes.transfer` express compatibility with restriction and morphisms identifying two realizations. `transport` identifies the scalar continuation conditions for every parameter path and choice of cuts. The sheaf comparison here does not assert injectivity on formal classes.

`entire` also handles an arbitrary finite weighted diagram whose transport identifies it with the given family of pairs and whose initial fiber surjects onto homology along paths. The Čech case derives those conditions automatically. The closed proposition is `SharpPeriods.AlgebraicBundleClasses.Claims`, proved by `SharpPeriods.AlgebraicBundleClasses.verified`.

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

* `Probe.morph` and `Probe.kahler` give horizontal maps from
  the intrinsic completed cohomology in any degree to the smooth
  chart module and the ordinary Kähler module. `kahler_class`
  identifies the actual pullback on cocycles. `compares_connection`
  proves the rule for arbitrary absolute lifts of those cocycles.
* `Probe.compare` gives a horizontal isomorphism onto the
  degree subspace `deRham` when the smooth charts realize the
  same algebraic diagram, allowing a surjective change of
  presentation with the pulled-back ideals. The Jacobian
  calculation in `Affine.smooth` splits the first infinitesimal
  neighborhood, so formal smoothness needs no separate proof.
* `Pair.cover` builds the relative diagram of an embedded smooth
  projective pair. `Pair.origin` proves geometric origin of its
  intrinsic connection. `Pair.presented` and `quotient` allow
  other presentations. `Pair.complementary` applies on the
  complementary opens of projective logarithmic pairs.
* `unrestricted`, `projective` and `complementary` give graph
  definability on semialgebraic cuts. `detected` works for a
  singular pair when the pullback of the specified subsystem
  remains independent in a module of geometric origin.

The comparison for an arbitrary probe need not be injective.
This development does not produce smooth probes detecting the
cohomology of every singular pair.

</details>

<a name="periodalgebraicbundleintrinsic"></a>

<details>
<summary>Integration on the intrinsic sheaf · <code>PeriodAlgebraicBundleIntrinsic</code></summary>

[Lean source](../PeriodAlgebraicBundleIntrinsic.lean)

`SharpPeriods.AlgebraicBundleIntrinsic.verified` proves `Claims`.
For a homologically stable family over a smooth complex scheme, assume
the total family is separated over the base and both it and its
closed marking are smooth over the base. Integration then gives a
unique isomorphism from the sheaf of local completed de Rham
classes to the underlying sheaf of sections of **any** regular
singular algebraic realization of the relative Betti cohomology.
`canonical` applies to the constructed realization for any choice of
shift. The isomorphism holds over the whole base.

* `equal` compares two local classes on smaller common affine covers
  through every scheme point. Equality of all periods there gives
  equality of the cohomology classes by
  `AlgebraicBundleSmooth.faithful`.
* `near` realizes an arbitrary bundle section by a class near each
  scheme point. `surjective` glues these classes by `equal`.
* `bijective` and `comparison` identify the regular sections on
  every Zariski open. The sheaf isomorphism is stated for the
  underlying sheaves of sets. The chart comparison in
  `AlgebraicBundleSmooth.sections` is linear over the coordinate
  ring.

For a family with singular terms the forward comparison, uniqueness
of each bundle section, and compatibility with transport are available
in [`PeriodAlgebraicBundleClasses`](#periodalgebraicbundleclasses).

</details>

<a name="periodalgebraicbundleintersections"></a>

<details>
<summary>Intrinsic comparison for singular pairs with smooth closed intersections · <code>PeriodAlgebraicBundleIntersections</code></summary>

[Lean source](../PeriodAlgebraicBundleIntersections.lean)

`SharpPeriods.AlgebraicBundleIntersections.verified` proves a unique isomorphism of genuine algebraic left D-modules from the intrinsic completed relative de Rham sheaf to the constructed Betti realization and to any regular-singular realization of the same degree. Its evaluation on every Zariski open agrees with integration of the original completed classes.

The base is a smooth stratum. The pair has the homological stability of `GeometricPeriods.Pair`, and the source morphism is separated and locally of finite type. Both the source and the marked subscheme must satisfy `Whole` relative to this base. One sufficient condition, `cover`, is a finite closed cover all of whose nonempty collections of pieces intersect on the support of a reduced closed subscheme smooth over the base. Multiplicities do not enter the hypothesis. The more general recursive condition `Parts` permits repeated unions with the same condition on their intersections.

`intersections` derives the algebraic criterion from these geometric assumptions. `chart` applies the full completed comparison on each affine parameter chart. `isomorphism` glues back on the entire given stratum. It requires no further shrinking of the family and no separate lower-degree models. It applies in particular to unions with relative normal crossings having such a closed cover. It does not assert an intrinsic isomorphism for all irreducible singularities.

</details>

<a name="periodalgebraicbundlereduced"></a>

<details>
<summary>Comparison after reduction · <code>PeriodAlgebraicBundleReduced</code></summary>

[Lean source](../PeriodAlgebraicBundleReduced.lean) · [Supporting files](../PeriodAlgebraicBundleReduced/)

`SharpPeriods.AlgebraicBundleReduced.verified` proves `Claims`. The base is a smooth stratum carrying the homologically locally constant pair of `GeometricPeriods.Pair`. The source morphism is separated and locally of finite type. No smoothness of the original terms, reducedness, or bound on the nilpotents is required.

- `SmoothReduction p` means that some surjective closed immersion from a reduced scheme into the source of `p` has smooth composite with `p`. Thus it asks for smoothness on the reduced scheme. `SmoothReduction.apply` proves independence of the chosen immersion.
- `intersections` transfers this hypothesis for the source and marked scheme to every affine intersection over each base chart. The proof works with actual scheme pullbacks and the quotient by the nilradical.
- `chart` and `comparison` use nilpotent invariance of completed de Rham cohomology, naturality under reduction and the unchanged Betti transport.
- `isomorphism` glues on any cofinal system of comparison charts. `reduction` gives the unique comparison of sheaves of algebraic left D-modules computing integration. It applies to every regular realization, including `GeometricGlobal.image`.

The smoothness hypothesis concerns the reduced source and marked scheme **over the stratum**.

</details>

<a name="periodalgebraicbundleactual"></a>

<details>
<summary>The analytic de Rham comparison for the intrinsic scheme sheaf · <code>PeriodAlgebraicBundleActual</code></summary>

[Lean source](../PeriodAlgebraicBundleActual.lean)

`SharpPeriods.AlgebraicBundleActual.Actual P d` refers to the intrinsic sheaf of completed relative classes of the given family P, with its canonical flat connection. It asserts finite local freeness, the derived analytic de Rham comparison with the relative Betti cohomology sheaf shifted by d, global nilpotence, regular singularities and rational residue exponents on curve tests. The identity on the given module computes the period of every intrinsic section on every open.

`matrix` transfers the connection equation through a scheme module isomorphism. `transport` proves both directions of the correspondence of horizontal germs. `image` takes the intrinsic module and the Gauss–Manin connection themselves as the module and connection of a `GeometricPeriods.Image`.

`verified` gives this realization on the **whole given family** under the local atlas condition, separatedness and local finite type. The smoothness and homological stability conditions are part of `GeometricPeriods.Pair`. It also proves that realization on the intrinsic module by integration in this sense is equivalent to the universal isomorphism statement `AlgebraicBundleSupportedPull.Computed`.

</details>

## Original sections under change of base

[The horizontal map](#periodalgebraicbundleactualsections) takes a section on the original base to the realization for the pulled-back family. The [kernel test](#periodalgebraicbundleactualkernel) detects equality of all period values, even when the original base is singular or nonreduced.

<a name="periodalgebraicbundleactualbase"></a>

<details>
<summary>Original classes on an arbitrary Betti stratum · <code>PeriodAlgebraicBundleActualBase</code></summary>

[Lean source](../PeriodAlgebraicBundleActualBase.lean)

`SharpPeriods.AlgebraicBundleActualBase.verified` starts with a separated morphism of finite type complex schemes and a closed marking. It makes no smoothness or stability assumption on the original base or family. Let an intrinsic section of completed relative cohomology be given on an arbitrary Zariski open of this original base.

After any algebraic base change from a smooth finite type scheme on which the pulled-back Betti family is homologically stable, the original section induces a unique algebraic section of every regular realization of the **pulled-back** direct image. The domain may be any open above the domain of the original class. `Matches` compares every value using the actual base-change identification of fiber homology. `reads` identifies the restriction to any adapted site with the comparison of the termwise pullback of the class.

`all` produces a single frontier partition of the original base for all degrees. It includes existence of a globally nilpotent regular realization on the pieces and applies to further maps whose images lie in a piece. It computes the original integration functional on every fiber. It imposes no atlas support condition and makes no claim of injectivity or surjectivity from the original classes. See [`PeriodAlgebraicBundleActualSections`](#periodalgebraicbundleactualsections) for the corresponding horizontal morphism of algebraic module sheaves.

</details>

<a name="periodalgebraicbundleactualchange"></a>

<details>
<summary>Algebraic base change of a local completed representative · <code>PeriodAlgebraicBundleActualChange</code></summary>

[Lean source](../PeriodAlgebraicBundleActualChange.lean)

`SharpPeriods.AlgebraicBundleActualChange.verified` follows a completed relative class on the **original family** through any morphism of locally finite type complex bases. The family map must be separated and locally of finite type and its marking must be closed. Neither base smoothness nor homological stability is required here.

`adapt` constructs the Cartesian map between nested affine diagrams, retaining its projection to the ambient scheme. `Adapted.square` proves commutativity on the actual topological pairs and `Adapted.pushes` on their singular homology. `Adapted.change` applies the induced maps of the algebraic diagrams to the cohomology class.

`around` provides such a representative around every scheme point of the new base above the domain of the section. `periods` proves equality of the original and restricted functionals under the canonical base-change isomorphism of the fiber homology. There is no claim here that arbitrary relative cohomology modules commute with base change.

</details>

<a name="periodalgebraicbundleactualpairing"></a>

<details>
<summary>Intrinsic base change on every Čech representative · <code>PeriodAlgebraicBundleActualPairing</code></summary>

[Lean source](../PeriodAlgebraicBundleActualPairing.lean) · [Supporting files](../PeriodAlgebraicBundleActualPairing/)

`SharpPeriods.AlgebraicBundleActualPairing.verified` separates two questions about the intrinsic relative de Rham sheaf.

1. If integration identifies the cohomology sheaf of the **new family** with its regular Betti realization, there is a unique horizontal morphism from the original sheaf to the pushforward of the new sheaf. On every adapted open and every original representative this morphism is exactly the termwise algebraic change of the completed cohomology class.
2. If both families have smooth, homologically stable bases and both intrinsic sheaves compute their regular realizations, the adjoint map from the scheme-module pullback is an isomorphism. It obeys the covariant derivative chain rule and is uniquely characterized by the stated conditions.

[Pull](../PeriodAlgebraicBundleActualPairing/Pull.lean) proves `computes` and `faithful`, the two directions relating the termwise condition and period evaluation. `pulls` identifies the pullback isomorphism.

[The scheme theorem](../PeriodAlgebraicBundleActualPairing.lean) gives a single finite frontier partition in all degrees for the supported atlas class, including affine pairs that satisfy the two algebraic support tests. From the original family to any smooth algebraic base mapping into a piece, it yields the morphism in the first assertion. Starting on that restricted family it yields a shifted analytic de Rham realization of the intrinsic module and pullback isomorphisms as in the second assertion for every further smooth finite type base. It does not claim that the initial restriction is an isomorphism on an unstable original base.

</details>

<a name="periodalgebraicbundleactualpull"></a>

<details>
<summary>Intrinsic comparison and pullback on smooth strata · <code>PeriodAlgebraicBundleActualPull</code></summary>

[Lean source](../PeriodAlgebraicBundleActualPull.lean)

`SharpPeriods.AlgebraicBundleActualPull.Pulls` gives the unique isomorphism from the scheme-module pullback of a completed relative sheaf to another completed relative sheaf. It is characterized by the integration pairing with actual cycles and the covariant derivative chain rule in algebraic coordinates. `inverse` applies to any two smooth homologically stable families with compatible Betti transport for which intrinsic comparison computes the entire bundle.

`Universal` includes the intrinsic derived realization and this pullback isomorphism for *every* further base change from a smooth finite type complex scheme. The morphism itself need not be smooth. For the original family the theorem assumes the local supported atlas condition and the stronger topological criterion `RelativeBetti.Geometric.Supports` on the whole base.

`verified` also constructs one finite frontier partition for every degree under the atlas condition. The universal result starts on each **restricted family**. The initial passage from an unstable original base to a stratum is outside this pullback isomorphism. For affine pairs the algebraic support condition is required on the coordinate ring and the quotient by the marking ideal.

</details>

<a name="periodalgebraicbundleactualsections"></a>

<details>
<summary>A horizontal morphism from the original relative sheaf · <code>PeriodAlgebraicBundleActualSections</code></summary>

[Lean source](../PeriodAlgebraicBundleActualSections.lean) · [Supporting files](../PeriodAlgebraicBundleActualSections/)

`SharpPeriods.AlgebraicBundleActualSections.verified` starts with a separated morphism of finite type complex schemes and a closed marking. The base may be singular or nonreduced. The source in the theorem is the **original** intrinsic relative cohomology sheaf, with its canonical connection. The target is the scheme-module pushforward of a regular algebraic realization of the relative Betti direct image of the **pulled-back family** on a smooth homologically stable base.

`Correct` gives a unique morphism with the original integration pairing under the canonical fiber homology identification. The morphism intertwines covariant derivatives for every pair of related algebraic vector fields. `all` produces a single finite frontier partition for all degrees, with this result for every smooth finite type base mapping into a piece. There is no support condition on the original family.

- [Transfer](../PeriodAlgebraicBundleActualSections/Transfer.lean) constructs the morphism of sheaves. It proves the derivative identity on the affine diagrams by detecting a derivation after étale restriction and applying naturality of the completed Gauss–Manin operator.
- [The scheme theorem](../PeriodAlgebraicBundleActualSections.lean) proves the global derivative equation by localization and combines it with the partition.

In this generality the comparison is a morphism. The hypotheses for a two-sided inverse on intrinsic classes appear in [`PeriodAlgebraicBundleActualPairing`](#periodalgebraicbundleactualpairing).

</details>

<a name="periodalgebraicbundleactualkernel"></a>

<details>
<summary>Detecting equality of the original periods · <code>PeriodAlgebraicBundleActualKernel</code></summary>

[Lean source](../PeriodAlgebraicBundleActualKernel.lean)

For a separated morphism of finite type complex schemes with a closed marking, `SharpPeriods.AlgebraicBundleActualKernel.verified` constructs a finite frontier partition carrying regular realizations in all degrees. The base may be singular, nonreduced, or unstable. The kernel and independence theorems work for **any** such partition and choice of regular realizations.

On each Zariski open V of the original base, `Models.record` sends an original class to the tuple of its algebraic sections on the inverse images of V in the strata. `Models.equal` proves that two tuples agree precisely when the two original classes integrate to the same scalar on every relative homology class of every fiber over a complex point of V. In particular, `Models.zeroSet` identifies the kernel with the explicit intersection of the kernels of the original fiber evaluations.

`Models.unique` identifies this quotient of the original section module with the image of the tuple map. `Models.canonical` gives a unique linear equivalence between the images for any two choices, sending each tuple to the tuple of the same original section. `Models.preserves` shows that the common kernel is stable under vector fields admitting local lifts tangent to the pieces. The image here is the range of the map on sections over V. No assertion of surjectivity onto all tuples is made.

**Related comparison results**

- [Original completed sections](#periodalgebraicbundleactualsections) gives the unique horizontal morphism from the original relative sheaf into each direct image of a regular realization on a smooth Betti stratum.
- [Smooth hypercovers](#periodalgebraicbundlehypercover) gives an isomorphism for the total relative cohomology of smooth affine resolutions of arbitrary singular pairs on a suitable partition.
- [Intrinsic pullback on representatives](#periodalgebraicbundleactualpairing) gives the intrinsic isomorphism and its behavior under base change once integration computes the whole cohomology sheaf. The theorem constructs such strata for the supported affine atlas class.
- [Iterated cones](#periodalgebraicbundletower) and [unions with smooth intersections](#periodalgebraicbundleintersections) give sufficient geometric hypotheses for the stronger intrinsic result.

</details>
