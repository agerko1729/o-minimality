# Scalar periods and quantitative bounds

[Guides by topic](../README.md#guides-by-topic) · [Module index](modules.md) · [Proof of Theorem 1.1](../../../../docs/SharpPeriods.md)

How do you get from an integral to a bound on its graph or on the components of a polynomial zero set? Start with [the language of Theorem 1.1](#periodgeometriclanguage) to see which scalar graphs are admitted. Then use [the presentation theorem](#periodrealized) to find the data and costs needed for an estimate. The theorem chooses one filtration and one exponent function before the cycle and the polynomial test.

The central distinction is between membership in the language and cost in the filtration. For a singular pair, the existence of a comparison with a smooth diagram gives no bound on the size of such a diagram. For the construction of the comparison see [Betti and de Rham cohomology](comparison.md).

## Topics

Expand a module for selected results, hypotheses and source links. **Full note** links to the unabridged discussion. The Lean source specifies the complete hypotheses.

- [The scalar theorem and its generators](#the-scalar-theorem-and-its-generators)
- [Costs of explicit presentations](#costs-of-explicit-presentations)
- [Integrals and weighted volumes](#integrals-and-weighted-volumes)
- [Chains, forms and finite diagrams](#chains-forms-and-finite-diagrams)
- [Intrinsic classes on scheme pairs](#intrinsic-classes-on-scheme-pairs)
- [Graph bounds from differential equations](#graph-bounds-from-differential-equations)
- [Continuing a scalar branch](#continuing-a-scalar-branch)
- [Equations of projective families](#equations-of-projective-families)
- [Arithmetic of Gauss–Manin equations](#arithmetic-of-gaussmanin-equations)
- [Constructing a regular bundle on the stratum](#constructing-a-regular-bundle-on-the-stratum)
- [Removing apparent poles](#removing-apparent-poles)
- [Algebraizing sections and maps](#algebraizing-sections-and-maps)

## The scalar theorem and its generators

A generator pairs a section with a class transported along paths. Check what must be [single-valued](#periodgeometricscalar). Different paths can return different classes while giving the same scalar. The [grouped results](#periodgeometricresults) list the comparisons used in the proof.

<a name="periodgeometriclanguage"></a>

<details>
<summary>The language in Theorem 1.1 · <code>PeriodGeometricLanguage</code></summary>

[Lean source](../PeriodGeometricLanguage.lean) · [Supporting files](../PeriodGeometricLanguage/)

[Canonical](../PeriodGeometricLanguage/Canonical.lean) takes a smooth, finite-type stratum
of complex dimension $d$ and the [constructed rational perverse
realization](../PeriodRelativeBettiRealization/Canonical.lean)
of an algebraic pair in degree $k+d$. Each generator is a
[single scalar graph](../PeriodGeometricScalar/Graphs.lean) in affine
coordinates. Lean proves equality of the individual graph predicates
with the expansion allowing every regular perverse realization.
This equality also holds for any selection that gives a regular
realization for each pair on these strata.

[PeriodGeometricLanguage/Filtration](../PeriodGeometricLanguage/Filtration.lean) · [PeriodGeometricLanguage/Theorem](../PeriodGeometricLanguage/Theorem.lean) · [PeriodTheorem11](../PeriodTheorem11.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/periods.md#periodgeometriclanguage)

</details>

<a name="periodgeometricscalar"></a>

<details>
<summary>Scalar period graphs · <code>PeriodGeometricScalar</code></summary>

[Lean source](../PeriodGeometricScalar.lean) · [Supporting files](../PeriodGeometricScalar/)

[Graphs](../PeriodGeometricScalar/Graphs.lean) allows one algebraic section on an affine open and one complex output, in two real coordinates. [Domain](../PeriodGeometricScalar/Domain.lean) identifies the semialgebraic domain with the corresponding points of the base. [`GeometricPeriods.From`](../PeriodGeometricPeriods/Branches.lean) requires agreement of scalar **values at endpoints**. On a lower-dimensional domain this can be weaker than agreement of ambient germs. The initial cycle need not return to itself around a loop.

[PeriodGeometricScalar/Theorem](../PeriodGeometricScalar/Theorem.lean) · [PeriodCommon/Restricted](../PeriodCommon/Restricted.lean) · [checks/ScopeCheck](../../checks/ScopeCheck.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/periods.md#periodgeometricscalar)

</details>

<a name="periodgeometricperiods"></a>

<details>
<summary>Algebraic readings and continuation · <code>PeriodGeometricPeriods</code></summary>

[Lean source](../PeriodGeometricPeriods.lean) · [Supporting files](../PeriodGeometricPeriods/)

[Travel](../PeriodGeometricPeriods/Travel.lean) and [Branches](../PeriodGeometricPeriods/Branches.lean) express evaluation of algebraic sections against cycles carried along paths. [Recover](../PeriodGeometricPeriods/Recover.lean) relates these readings to bundle coordinates. [Criteria](../PeriodGeometricPeriods/Criteria.lean) and [Language](../PeriodGeometricPeriods/Language.lean) give sufficient conditions for definability and sharp estimates.

The [geometric comparison](#periodgeometriccomparison) proves the regularity and sphere conditions needed for the language. The [scalar language](#periodgeometriclanguage) uses one section at a time.

</details>

<a name="periodlocalperiods"></a>

<details>
<summary>Algebraic periods over nonaffine bases · <code>PeriodLocalPeriods</code></summary>

[Lean source](../PeriodLocalPeriods.lean) · [Supporting files](../PeriodLocalPeriods/)

`SharpPeriods.LocalPeriods.verified` gives the first-order
and sharp definability results for scalar periods of local
intrinsic classes on actual scheme pairs. The proofs use
the Betti and de Rham pairings of [`PeriodSchemePeriods`](#periodschemeperiods)
and the canonical changes of cover of [`PeriodCoverIndependence`](comparison.md#periodcoverindependence).

[comparison](comparison.md#periodrelativebettirealization) · [comparison](comparison.md#periodrelativebettimonodromy) · [comparison](comparison.md#periodalgebraicbundleactualsections) · [comparison](comparison.md#periodalgebraicbundleactualkernel) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/periods.md#periodlocalperiods)

</details>

<a name="periodgeometricproducts"></a>

<details>
<summary>Locally trivial families already generate all period-definable sets · <code>PeriodGeometricProducts</code></summary>

[Lean source](../PeriodGeometricProducts.lean) · [Supporting files](../PeriodGeometricProducts/)

[`GeometricProducts.verified`](../PeriodGeometricProducts/Theorem.lean) proves Theorem 1.1 for two smaller classes of scalar graphs.

* `products` requires a local product of the whole topological pair at each base point. It drops the alternative criterion of homological stability.
* [`selection`](../PeriodGeometricProducts/Families.lean) also requires a smooth affine morphism with affine base and empty marking. The base is smooth of pure dimension. These are absolute periods.

[PeriodGeometricProducts/Partition](../PeriodGeometricProducts/Partition.lean) · [PeriodGeometricProducts/Reduction](../PeriodGeometricProducts/Reduction.lean) · [PeriodGeometricProducts/Choice](../PeriodGeometricProducts/Choice.lean) · [comparison](comparison.md#periodrelativebettigeometric) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/periods.md#periodgeometricproducts)

</details>

<a name="periodgeometricresults"></a>

<details>
<summary>Checking the geometric comparison · <code>PeriodGeometricResults</code></summary>

[Lean source](../PeriodGeometricResults.lean) · [Supporting files](../PeriodGeometricResults/)

Start with [Theorem 1.1](../PeriodTheorem11.lean) and the
[mathematical scope of the proof](../../../../docs/SharpPeriods.md#geometric-periods).
The [combined supplement](../PeriodResults.lean) imports the
theorem and six groups of geometric results. Each field of a group is a named
closed proposition, with its proof given in the second part of the
same file.

[PeriodGeometricResults/Generators](../PeriodGeometricResults/Generators.lean) · [PeriodGeometricResults/Comparison](../PeriodGeometricResults/Comparison.lean) · [PeriodGeometricResults/Betti](../PeriodGeometricResults/Betti.lean) · [PeriodGeometricResults/Bundles](../PeriodGeometricResults/Bundles.lean) · [PeriodGeometricResults/Arithmetic](../PeriodGeometricResults/Arithmetic.lean) · [PeriodGeometricResults/Specializations](../PeriodGeometricResults/Specializations.lean) · [targets](../targets.txt) · [scripts/AuditAdditions](../../../../scripts/AuditAdditions.lean) · [SharpPeriods](../../../../docs/SharpPeriods.md#verification) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/periods.md#periodgeometricresults)

</details>

## Costs of explicit presentations

First identify the input in [the common filtration](#periodrealized). Then count coefficient maps and [restrictions on the branch domain](#perioddomains). Keep the degree of a polynomial test separate from the size of the fiber and form descriptions.

<a name="periodrealized"></a>

<details>
<summary>One filtration for algebraic period presentations · <code>PeriodRealized</code></summary>

[Lean source](../PeriodRealized.lean) · [Supporting files](../PeriodRealized/)

[`SharpPeriods.Realized.verified`](../PeriodRealized.lean)
has two parts.

1. [Languages.lean](../PeriodRealized/Languages.lean) proves that the first-order
   sets generated by explicit smooth projective periods, direct
   chart presentations and supplied diagrams are exactly those
   generated by semialgebraic parameter integrals. The projective
   generators alone suffice. Real parameters are allowed.
2. [Estimates.lean](../PeriodRealized/Estimates.lean) constructs one effective sharp
   filtration, with effective sharp cell decomposition, for the
   whole language. It simultaneously gives the graph and zero
   bounds for direct periods, diagram periods and integrals, and
   includes the absolute convergence condition. The unquantified
   analytic cost is
   $\big(A,(A+3)(D+A+2)^{1000^{b+a+2}}\big)$.
   The sharp cost is $(A,D)$. Here $A$ may be `periodFormat` or
   $U_{630}(N)=L_0^{\circ 630}(2^{20}+N)$.

[PeriodCyclic](../PeriodCyclic.lean) · [PeriodCommon/Restricted](../PeriodCommon/Restricted.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/periods.md#periodrealized)

</details>

<a name="periodintrinsic"></a>

<details>
<summary>Absolute and relative periods in local coordinates · <code>PeriodIntrinsic</code></summary>

[Lean source](../PeriodIntrinsic.lean) · [Supporting files](../PeriodIntrinsic/)

[`SharpPeriods.Intrinsic.branches_verified`](../PeriodIntrinsic/Branches.lean) gives the
unquantified graph and polynomial zero bounds with `periodFormat`. [`input_verified`](../PeriodIntrinsic/Input.lean) also admits quantified cuts
and the smaller bound $L_0^{\circ 542}(2^{20}+N)$.
[PeriodRealized](../PeriodRealized.lean) places these and the
[finite diagram bounds](../PeriodDiagramAtlas.lean) in one filtration.

[PeriodIntrinsic/Syntax](../PeriodIntrinsic/Syntax.lean) · [PeriodIntrinsic/Evaluation](../PeriodIntrinsic/Evaluation.lean) · [PeriodIntrinsic/Family](../PeriodIntrinsic/Family.lean) · [PeriodIntrinsic/Represent](../PeriodIntrinsic/Represent.lean) · [PeriodIntrinsic/Independence](../PeriodIntrinsic/Independence.lean) · [PeriodIntrinsic/Selection](../PeriodIntrinsic/Selection.lean) · [PeriodIntrinsic/Pullback](../PeriodIntrinsic/Pullback.lean) · [PeriodIntrinsic/Density](../PeriodIntrinsic/Density.lean) · [PeriodIntrinsic/Comparison](../PeriodIntrinsic/Comparison.lean) · [PeriodIntrinsic/Local](../PeriodIntrinsic/Local.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/periods.md#periodintrinsic)

</details>

<a name="perioddomains"></a>

<details>
<summary>Quantified domains and geometric period bounds · <code>PeriodDomains</code></summary>

[Lean source](../PeriodDomains.lean) · [Supporting files](../PeriodDomains/)

This module proves the graph bounds directly for transported
zero-forms and exact relative one-forms. It also assembles the
cost of a branch from a quantified domain and bounds on the
values of a basis of periods. See [Theorem 1.1](../PeriodTheorem11.lean)
for the full geometric result.

[PeriodDomains/ZeroTheorem](../PeriodDomains/ZeroTheorem.lean) · [PeriodDomains/Relative](../PeriodDomains/Relative.lean) · [PeriodDomains/Syntax](../PeriodDomains/Syntax.lean) · [PeriodDomains/Majorant](../PeriodDomains/Majorant.lean) · [PeriodDomains/ZeroForms](../PeriodDomains/ZeroForms.lean) · [PeriodDomains/PointTransport](../PeriodDomains/PointTransport.lean) · [PeriodDomains/Closed](../PeriodDomains/Closed.lean) · [PeriodDomains/Fibers](../PeriodDomains/Fibers.lean) · [PeriodDomains/Sheets](../PeriodDomains/Sheets.lean) · [PeriodDomains/Linear](../PeriodDomains/Linear.lean) · [PeriodDomains/ExactIntegral](../PeriodDomains/ExactIntegral.lean) · [PeriodDomains/Formulas](../PeriodDomains/Formulas.lean) · [PeriodDomains/Signs](../PeriodDomains/Signs.lean) · [PeriodDomains/Elimination](../PeriodDomains/Elimination.lean) · [PeriodDomains/Decomposition](../PeriodDomains/Decomposition.lean) · [paper](../../paper.tex) · [PeriodDomains/Roots](../PeriodDomains/Roots.lean) · [PeriodDomains/Shapes](../PeriodDomains/Shapes.lean) · [PeriodDomains/Contraction](../PeriodDomains/Contraction.lean) · [PeriodDomains/Assembly](../PeriodDomains/Assembly.lean) · [PeriodDomains/Branches](../PeriodDomains/Branches.lean) · [PeriodDomains/Transport](../PeriodDomains/Transport.lean) · [PeriodDomains/Consequences](../PeriodDomains/Consequences.lean) · [PeriodIntegration](../PeriodIntegration.lean) · [PeriodRealized/Estimates](../PeriodRealized/Estimates.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/periods.md#perioddomains)

</details>

<a name="periodslots"></a>

<details>
<summary>Coefficients and rational parameter maps · <code>PeriodSlots</code></summary>

[Lean source](../PeriodSlots.lean) · [Supporting files](../PeriodSlots/)

[`Slots.verified`](../PeriodSlots/Claims.lean) counts real coefficient slots,
checks polynomial expansion in the real expression syntax and
bounds substitution by rational functions of the parameters.

[PeriodSlots/Complex](../PeriodSlots/Complex.lean) · [PeriodSlots/Template](../PeriodSlots/Template.lean) · [PeriodSlots/Substitution](../PeriodSlots/Substitution.lean) · [PeriodSlots/Applications](../PeriodSlots/Applications.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/periods.md#periodslots)

</details>

<a name="periodcounts"></a>

<details>
<summary>Quantitative period bounds · <code>PeriodCounts</code></summary>

[Lean source](../PeriodCounts.lean) · [Supporting files](../PeriodCounts/)

The bound `SharpPeriods.Counts.upper k N` is
`levelZero^[k] (2^20 + N)`. Import `PeriodCounts` for the closed
specification `SharpPeriods.Counts.verified`.

`Scales` bounds the raw packing cost, selector, coefficient norms,
sector presentations, both costs of the horizontal family, and
the sign tests for the admissible volume domain.

[PeriodWitness/Theorem](../PeriodWitness/Theorem.lean) · [periodvolumes-numerical-bound-in-arbitrary-dimension](#periodvolumes-numerical-bound-in-arbitrary-dimension) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/periods.md#periodcounts)

</details>

## Integrals and weighted volumes

The [volume reduction](#periodvolumes) treats the absolute convergence locus and the graph on that locus. Follow the [transport of moments](#periodtransport) for the equations used in the estimate. The reverse inclusion of definable sets uses special period families.

<a name="periodgeometricintegrals"></a>

<details>
<summary>Geometric periods and parameter integrals · <code>PeriodGeometricIntegrals</code></summary>

[Lean source](../PeriodGeometricIntegrals.lean) · [Supporting files](../PeriodGeometricIntegrals/) · `SharpPeriods.GeometricIntegrals.verified`

`decompose` partitions the affine open supporting an algebraic section. Over each piece, the graph of its single-valued scalar period is exactly the projected graph of a finite diagram of completed algebraic forms with an ordinary Betti pairing.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/periods.md#periodgeometricintegrals)

</details>

<a name="periodvolumes"></a>

<details>
<summary>Semialgebraic integrals · <code>PeriodVolumes</code></summary>

[Lean source](../PeriodVolumes.lean) · [Supporting files](../PeriodVolumes/)

[`volume_reduction_verified`](../PeriodVolumes/Rates.lean) converts a monotone
primitive recursive bound for weighted volumes into one for the
absolute convergence locus and the graph of the Lebesgue integral there.
The [numerical bound](#periodvolumes-numerical-bound-in-arbitrary-dimension) below
supplies the required estimate. `WeightedEstimate.quantified` gives separate bounds for format
and degree. It takes one weighted estimate and a real sign formula for the
partial graph of the integrand. Quantifiers may alternate, and the formula
may be arbitrarily long for a fixed list of tests.

[paper](../../paper.pdf) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/periods.md#periodvolumes)

</details>

<a name="periodvolumes-numerical-bound-in-arbitrary-dimension"></a>

<details>
<summary>Numerical bound in arbitrary dimension · <code>PeriodVolumes</code></summary>

[Lean source](../PeriodVolumes.lean) · [Supporting files](../PeriodVolumes/)

[`Bridge.volumes_verified` and `Bridge.integrals_verified`](../PeriodIntegral.lean)
prove uniform bounds using [flat equations for the moments](../../../../docs/SharpPeriods.md#flat-equations-for-weighted-volumes)
on a dense open set and [extension by continuity](../PeriodBridge/Closure.lean). Under arity and polynomial sign caps, `Witness.verified` gives $U_{225}$ for weighted volumes on the admissible locus and $U_{252}$ for integral graphs and absolute convergence.

[PeriodWitness/Theorem](../PeriodWitness/Theorem.lean) · [PeriodVolumes/Rates](../PeriodVolumes/Rates.lean) · [PeriodTemplates/Tree](../PeriodTemplates/Tree.lean) · [SharpPeriods](../../../../docs/SharpPeriods.md#the-explicit-bound) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/periods.md#periodvolumes-numerical-bound-in-arbitrary-dimension)

</details>

<a name="periodvolumes-polynomial-integrals-on-the-real-line"></a>

<details>
<summary>Polynomial integrals on the real line · <code>PeriodVolumes</code></summary>

[Lean source](../PeriodVolumes.lean) · [Supporting files](../PeriodVolumes/)

`Line.polynomial_integrals_verified : Line.Claims` is unconditional.
It gives one effective sharp filtration for all the specified graphs,
the absolute convergence loci and polynomial zero bounds.
`Line.input` constructs the data from a quantified formula and a
polynomial of any degree. A user with a sharper geometric bound on the
number of fiber components can supply it in `Line.Input`.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/periods.md#periodvolumes-polynomial-integrals-on-the-real-line)

</details>

<a name="periodtransport"></a>

<details>
<summary>Transport of real polynomial moments · <code>PeriodTransport</code></summary>

[Lean source](../PeriodTransport.lean) · [Supporting files](../PeriodTransport/)

Section 4.4 differentiates moments by a local flow. `SharpPeriods.Transport` instead regularizes the singular density on the radius-two ball and estimates the derivative error.

[SharpPeriods](../../../../docs/SharpPeriods.md#flat-equations-for-weighted-volumes) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/periods.md#periodtransport)

</details>

<a name="periodconverse"></a>

<details>
<summary>Converse inclusion of the period reduct · <code>PeriodConverse</code></summary>

[Lean source](../PeriodConverse.lean) · [Supporting files](../PeriodConverse/)

`SharpPeriods.Converse.verified` identifies the first-order
sets definable with real parameters by naming all semialgebraic integral
templates with those definable by naming the regularized simplex
moments of `Primitive`. Any expansion naming these moments also defines
the transported graphs of `Cycles.Geometric` and
`Triangulating.Embedded` periods.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/periods.md#periodconverse)

</details>

<a name="periodsphere"></a>

<details>
<summary>Smooth affine periods and semialgebraic integrals · <code>PeriodSphere</code></summary>

[Lean source](../PeriodSphere.lean) · [Supporting files](../PeriodSphere/)

The principal result is `SharpPeriods.Sphere.verified`.

**Which periods suffice?**

Take arbitrary complex polynomials $D_j(s,y)$ and $H(s,y,z)$.
Use the affine family

$$\sum_{i=0}^n y_i^2=1, \qquad z_j^2 D_j(s,y)=1$$

and its regular relative form
$`H\,d(y_1^2)\wedge\cdots\wedge d(y_n^2)`$.
Restrict the parameters to the open complex set where each
$D_j$ has strictly positive real part everywhere on the real sphere.
On the real sphere take the unique lifts with $\Re z_j\gt 0$.

[periodconverse](#periodconverse) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/periods.md#periodsphere)

</details>

<a name="periodaffinesphere"></a>

<details>
<summary>Scheme periods and semialgebraic integration · <code>PeriodAffineSphere</code></summary>

[Lean source](../PeriodAffineSphere.lean) · [Supporting files](../PeriodAffineSphere/)

`SharpPeriods.AlgSphere.verified` collects the realization of
smooth affine sphere periods and the converse for the intrinsic
periods on closed scheme pairs from [`PeriodSchemePeriods`](#periodschemeperiods).

[periodsphere](#periodsphere) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/periods.md#periodaffinesphere)

</details>

<a name="periodgeometricsphere"></a>

<details>
<summary>Sphere periods · <code>PeriodGeometricSphere</code></summary>

[Lean source](../PeriodGeometricSphere.lean) · [Supporting files](../PeriodGeometricSphere/)

[Domain](../PeriodGeometricSphere/Domain.lean) and [Cycles](../PeriodGeometricSphere/Cycles.lean) give the semialgebraic domain and transported sphere class. [Language](../PeriodGeometricSphere/Language.lean) turns the comparison into containment of the sphere generators. [Spheres](../PeriodGeometricDirect/Spheres.lean) supplies the comparison from algebraic forms.

</details>

<a name="periodcyclic"></a>

<details>
<summary>Smooth projective periods · <code>PeriodCyclic</code></summary>

[Lean source](../PeriodCyclic.lean) · [Supporting files](../PeriodCyclic/)

The closed target
`SharpPeriods.Cyclic.verified` combines a geometric certificate
for each generator with the first-order language comparison.
`same_sets` identifies the definable sets of `Generated K` with those
of `Templates.Integrals H`, for all price functions. In particular the
conclusion includes absolute convergence loci and arbitrary restrictions
admitted by the integral templates. The comparison uses real parameters.
`complex_verified : ComplexClaims` gives the same result with both
real coordinates of the complex periods.

[periodconverse](#periodconverse) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/periods.md#periodcyclic)

</details>

## Chains, forms and finite diagrams

To apply a graph estimate, follow the passage from a singular class to [triangulated cycles](#periodcycles), then to integrals of forms. A [charted diagram](#perioddiagramatlas) includes its maps and cocycle in the input.

<a name="periodcycles"></a>

<details>
<summary>Triangulated relative periods · <code>PeriodCycles</code></summary>

[Lean source](../PeriodCycles.lean) · [Supporting files](../PeriodCycles/)

For finite geometric simplicial pairs, `SharpPeriods.Cycles.Chains.comparison_verified` gives simplicial representatives of relative singular homology classes and relative fillings when a relative simplicial cycle is an ordinary relative boundary. Section 4.7 uses this comparison to integrate over cycles.

[PeriodWitness/Theorem](../PeriodWitness/Theorem.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/periods.md#periodcycles)

</details>

<a name="periodtriangulation"></a>

<details>
<summary>Effective semialgebraic triangulation · <code>PeriodTriangulation</code></summary>

[Lean source](../PeriodTriangulation.lean) · [Supporting files](../PeriodTriangulation/)

`SharpPeriods.Triangulating.hardt_verified` gives simultaneous Hardt triviality and triangulation for embedded semialgebraic families with arbitrary real coefficients.

[periodcycles](#periodcycles) · [periodvolumes](#periodvolumes) · [perioddomains](#perioddomains) · [PeriodIntegration](../PeriodIntegration.lean) · [periodelementary](#periodelementary) · [PeriodWitness/Theorem](../PeriodWitness/Theorem.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/periods.md#periodtriangulation)

</details>

<a name="periodelementary"></a>

<details>
<summary>Triangulation at fixed dimension · <code>PeriodElementary</code></summary>

[Lean source](../PeriodElementary.lean) · [Supporting files](../PeriodElementary/)

Import `PeriodElementary` for
`SharpPeriods.Elementary.verified`. The triangulation estimate
is unconditional. [`Witness.integrals_verified`](../PeriodWitness/Theorem.lean)
supplies the integration bound required by the last clause for period graphs.

[PeriodIntegration](../PeriodIntegration.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/periods.md#periodelementary)

</details>

<a name="periodfilling"></a>

<details>
<summary>Filling singular boundaries in semialgebraic spaces · <code>PeriodFilling</code></summary>

[Lean source](../PeriodFilling.lean) · [Supporting files](../PeriodFilling/)

The entry point is `SharpPeriods.Filling.filling_verified`. Let
$X$ embed topologically in $\mathbb R^m$ with semialgebraic image.
Fix a finite list $S$ of continuous semialgebraic singular
$n$-simplices in $X$. There is one finite list $T$ of
semialgebraic $(n+1)$-simplices such that every complex chain
supported in $S$ which is an ordinary singular boundary has a
filling supported in $T$. The coefficients are unrestricted. The
hypothesized ordinary filling needs no semialgebraic description.

[periodcycles](#periodcycles) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/periods.md#periodfilling)

</details>

<a name="periodstokes"></a>

<details>
<summary>Semialgebraic Stokes and relative periods · <code>PeriodStokes</code></summary>

[Lean source](../PeriodStokes.lean) · [Supporting files](../PeriodStokes/)

Import `PeriodStokes` from the periods source root. Names below are in
`SharpPeriods.Stokes`.

| Theorem | Content |
| --- | --- |
| `stokes_verified` | Stokes on every continuous semialgebraic simplex for complex-valued forms that are $C^1$ near its image |
| `simplex_stokes` | The same identity for forms valued in a finite-dimensional real normed space |
| `face_stokes` | The oriented face sum for a Mathlib singular simplex |
| `homology_verified` | Tame representatives of every relative class, tame fillings of all tame null classes and the unique relative integration pairing |
| `periods_verified` | The sharp filtration, graph costs and polynomial zero estimates for transported periods of `Differential` data, conditional on a uniform weighted integral bound |

**Approximation of the integral**

`Area` counts the pieces on which each projected simplex map has connected
fibers. The change of variables theorem bounds the integral of the absolute
Jacobian on these pieces. `Estimate` expands an alternating form into its
coordinate coefficients and minors.

[periodcycles](#periodcycles) · [PeriodWitness/Theorem](../PeriodWitness/Theorem.lean) · [PeriodIntegration](../PeriodIntegration.lean) · [periodgeometriclanguage](#periodgeometriclanguage) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/periods.md#periodstokes)

</details>

<a name="periodforms"></a>

<details>
<summary>Rational differential forms on an embedded pair · <code>PeriodForms</code></summary>

[Lean source](../PeriodForms.lean) · [Supporting files](../PeriodForms/)

[`SharpPeriods.Forms.lists_verified`](../PeriodForms/Lists.lean) gives `periodFormat` for lists of forms with polynomial numerators and denominators
in ambient fiber coordinates. It also gives the format
$L_0^{\circ 509}(2^{20}+N)$. For separately specified coordinate
maps and coefficient graphs see [PeriodIntrinsic](#periodintrinsic).

[PeriodForms/Charts](../PeriodForms/Charts.lean) · [PeriodForms/Tangents](../PeriodForms/Tangents.lean) · [PeriodForms/Restricted](../PeriodForms/Restricted.lean) · [PeriodForms/Pair](../PeriodForms/Pair.lean) · [PeriodForms/Family](../PeriodForms/Family.lean) · [PeriodForms/Guard](../PeriodForms/Guard.lean) · [PeriodForms/Bounds](../PeriodForms/Bounds.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/periods.md#periodforms)

</details>

<a name="periodaffinerings"></a>

<details>
<summary>Periods on diagrams of affine complex points · <code>PeriodAffineRings</code></summary>

[Lean source](../PeriodAffineRings.lean) · [Supporting files](../PeriodAffineRings/) · `SharpPeriods.AffineRings`

`affine` chooses generators of any finite-type complex algebra.
`Affine.locus_iff` and `Affine.fiber_iff` identify the coordinate
loci with actual complex points annihilating an ideal, optionally
over a prescribed point of the base.

[periodhartshorne](#periodhartshorne) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/periods.md#periodaffinerings)

</details>

<a name="perioddiagram"></a>

<details>
<summary>Periods of finite diagrams · <code>PeriodDiagram</code></summary>

[Lean source](../PeriodDiagram.lean) · [Supporting files](../PeriodDiagram/)

The declarations in this tree belong to
`SharpPeriods.Diagram`.

**Results**

`verified` collects the graph, comparison and inclusion theorems.

`periods` proves `Conclusion Embedded Boxes.periodFormat` given
`Volumes.IntegralBound (Counts.upper 252)`. The conclusion gives a
single effectively sharp filtration, the stated analytic graph bound
and the original degree in the sharp filtration.

[periodfilling](#periodfilling) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/periods.md#perioddiagram)

</details>

<a name="perioddiagramhomology"></a>

<details>
<summary>Rational diagram homology · <code>PeriodDiagramHomology</code></summary>

[Lean source](../PeriodDiagramHomology.lean) · [Supporting files](../PeriodDiagramHomology/)

The declarations are in
`SharpPeriods.Diagram`.

`homology_verified` gives the comparison with the rational
semialgebraic chains in the appendix. A `Geometry` with rational
weights has this comparison on every valid fiber in every
homological degree.

[perioddiagram](#perioddiagram) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/periods.md#perioddiagramhomology)

</details>

<a name="perioddiagramatlas"></a>

<details>
<summary>Charted finite de Rham diagrams · <code>PeriodDiagramAtlas</code></summary>

[Lean source](../PeriodDiagramAtlas.lean) · [Supporting files](../PeriodDiagramAtlas/)

The graph theorems are in
`SharpPeriods.Diagram.Charted`.

**Theorems**

* `periods` gives `Diagram.Conclusion Presented Boxes.periodFormat`.
  `periods_small` uses `Counts.upper 630`. Both use the proved
  integral estimate `Witness.integrals_verified`.
* `Presented.price_format` and `Presented.price` give the direct
  analytic graph estimates for one period. `Presented.definable`
  and `included` put these graphs in any reduct containing the
  semialgebraic integral language.
* `Given.price` replaces the tree hypotheses by sign budgets at
  depth j and gives depth j + 625.
* `Admits.cost` and `Admits.definable` work directly with a supplied
  pairing. It suffices that an `Input` computes the pairing at the
  slots reached by the graph domain.

[perioddiagram](#perioddiagram) · [periodintrinsic](#periodintrinsic) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/periods.md#perioddiagramatlas)

</details>

<a name="periodgeometricdiagram"></a>

<details>
<summary>Diagram transport and period pairings · <code>PeriodGeometricDiagram</code></summary>

[Lean source](../PeriodGeometricDiagram.lean) · [Supporting files](../PeriodGeometricDiagram/)

[Link](../PeriodGeometricDiagram/Link.lean) relates the homology of a diagram to the relative homology of the pair. [Continuation](../PeriodGeometricDiagram/Continuation.lean) tracks classes along paths. [Change](../PeriodGeometricDiagram/Change.lean) transports evaluation under change of coordinates.

[GeometricDirect](#periodgeometricdirect) uses these identifications to realize the diagram equations in the Betti system.

</details>

<a name="periodgeometricsingle"></a>

<details>
<summary>Relative forms on a single pair · <code>PeriodGeometricSingle</code></summary>

[Lean source](../PeriodGeometricSingle.lean) · [Supporting files](../PeriodGeometricSingle/)

[Class](../PeriodGeometricSingle/Class.lean), [Cycle](../PeriodGeometricSingle/Cycle.lean) and [Value](../PeriodGeometricSingle/Value.lean) identify the form class, transported cycle and evaluation in the diagram of a single relative pair. [Section](../PeriodGeometricSingle/Section.lean) and [Algebraic](../PeriodGeometricSingle/Algebraic.lean) produce algebraic sections for finite lists of the transported forms.

</details>

<a name="periodgeometricevaluation"></a>

<details>
<summary>Integration in the comparison isomorphism · <code>PeriodGeometricEvaluation</code></summary>

[Lean source](../PeriodGeometricEvaluation.lean) · [Supporting files](../PeriodGeometricEvaluation/)

`SharpPeriods.GeometricEvaluation.verified` evaluates diagram comparisons by integration over semialgebraic simplices. It computes the intrinsic pairing for closed relative forms on smooth affine families with empty marking. Every absolute class on a complex affine algebraic set has a semialgebraic representative.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/periods.md#periodgeometricevaluation)

</details>

## Intrinsic classes on scheme pairs

Start with [periods of actual scheme pairs](#periodschemeperiods). Trace the representatives from affine rings and embeddings through a Čech cover. For variation along paths in the base, see [the covariant derivative and transport](#periodcovariant).

<a name="periodschemeperiods"></a>

<details>
<summary>Intrinsic periods on scheme pairs · <code>PeriodSchemePeriods</code></summary>

[Lean source](../PeriodSchemePeriods.lean) · [Supporting files](../PeriodSchemePeriods/)

`SharpPeriods.Schemes.scheme_periods_verified` collects the
pairing, base-change, continuation and sharp definability results.

Take a complex scheme `X` over an affine complex base and a
closed immersion `Y → X`. The base algebra is nonzero and
of finite type. Use a finite cover with affine finite-type
intersections on `X` and `Y`. [`PeriodSchemes`](#periodschemes) constructs
such covers for separated finite-type families. The fibers
and the closed subschemes may be singular or nonreduced.

[comparison](comparison.md#periodhomotopy) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/periods.md#periodschemeperiods)

</details>

<a name="periodschemes"></a>

<details>
<summary>Complex schemes and algebraic period diagrams · <code>PeriodSchemes</code></summary>

[Lean source](../PeriodSchemes.lean) · [Supporting files](../PeriodSchemes/)

This development starts from Mathlib morphisms of schemes over
`Spec ℂ`. Its main statements are in `SharpPeriods.Schemes`.
`verified` packages the topology, transport and cost theorems.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/periods.md#periodschemes)

</details>

<a name="periodalgebraicpairs"></a>

<details>
<summary>Ordinary relative periods on algebraic pairs · <code>PeriodAlgebraicPairs</code></summary>

[Lean source](../PeriodAlgebraicPairs.lean) · [Supporting files](../PeriodAlgebraicPairs/)

For a pair of ideals in a finite type complex algebra over a finite type base, `ClosedPair.graph_bound` fixes a completed relative de Rham class. The graph estimate has a constant depending on the rings and the class.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/periods.md#periodalgebraicpairs)

</details>

<a name="periodembeddings"></a>

<details>
<summary>Compatible algebraic embeddings of intersections · <code>PeriodEmbeddings</code></summary>

[Lean source](../PeriodEmbeddings.lean) · [Supporting files](../PeriodEmbeddings/) · `SharpPeriods.Embeddings`

`generators` chooses a finite polynomial presentation of every
coordinate algebra. `Generators.ambient` enlarges the variables
at each intersection to include all the generators on its faces.
`Generators.smooth` proves smoothness of every ambient algebra over
the base.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/periods.md#periodembeddings)

</details>

<a name="periodcech"></a>

<details>
<summary>Relative periods on finite Čech covers · <code>PeriodCech</code></summary>

[Lean source](../PeriodCech.lean) · [Supporting files](../PeriodCech/)

The entry point is [`PeriodCech.lean`](../PeriodCech.lean). The bundled theorems are
`SharpPeriods.Cech.comparison_verified`, `periods_verified` and
`verified`. The singular theory uses coefficients in ℂ.

**Comparison and transport**

`shape m` uses the nonempty ordered intersections of the m charts.
Adjoining vertex zero marks the part in the relative subspace.
Deleting vertex zero has coefficient +1. The other deletions
change sign when zero is present. The vertical differential carries
the usual column sign. This gives the cone for the pair.

[periodcycles](#periodcycles) · [periodsphere](#periodsphere) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/periods.md#periodcech)

</details>

<a name="periodhartshorne"></a>

<details>
<summary>Periods of completed algebraic classes · <code>PeriodHartshorne</code></summary>

[Lean source](../PeriodHartshorne.lean) · [Supporting files](../PeriodHartshorne/) · `SharpPeriods.Hartshorne`

The input is a finite diagram of
ambient coordinate rings, ideals, and pullbacks preserving the
ideals. The loci themselves can be singular.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/periods.md#periodhartshorne)

</details>

<a name="periodbetti"></a>

<details>
<summary>Betti transport and scalar monodromy · <code>PeriodBetti</code></summary>

[Lean source](../PeriodBetti.lean) · [Supporting files](../PeriodBetti/) · `SharpPeriods.Variation.Paths`

**Along a path**

`travels` proves unique transport along a path of
scheme points covered by local products of pairs.
`moving` is the linear equivalence between homology at
any two times.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/periods.md#periodbetti)

</details>

<a name="periodbettimodel"></a>

<details>
<summary>Models of the same family of pairs · <code>PeriodBettiModel</code></summary>

[Lean source](../PeriodBettiModel.lean) · [Supporting files](../PeriodBettiModel/)

The grouped target is [`SharpPeriods.BettiModel.verified`](../PeriodBettiModel/Theorem.lean). A homeomorphism in every fiber must preserve the relative subsets, and both directions must be jointly continuous over the base.

[Product.lean](../PeriodBettiModel/Product.lean) transports local products. [Path.lean](../PeriodBettiModel/Path.lean) compares the two families pulled back to a whole path. In every degree, the resulting maps commute with actual singular cohomology transport, preserve the integral lattice and identify the germs of the Betti local systems. [Flat.lean](../PeriodBettiModel/Flat.lean) also gives a test for parallel subspaces in terms of transport.

</details>

<a name="periodcovariant"></a>

<details>
<summary>Periods of a closed scheme pair on a smooth base · <code>PeriodCovariant</code></summary>

[Lean source](../PeriodCovariant.lean) · [Supporting files](../PeriodCovariant/)

For a finitely generated Gauss–Manin stable subsystem, on a smooth base with local products of pairs, `SharpPeriods.Variation.Covariant.verified` shows that evaluation on transported cycles gives horizontal sections of the dual.

[comparison](comparison.md#periodsmoothbase) · [periodlocalperiods](#periodlocalperiods) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/periods.md#periodcovariant)

</details>

## Graph bounds from differential equations

Read [the regular real zero criterion](#periodcriterion) alongside the [graph estimates for rational systems](#periodgeometry). For quantitative use, trace the sizes of the alterations, gauges and chart selections.

<a name="periodcriterion"></a>

<details>
<summary>Regular real zero criterion · <code>PeriodCriterion</code></summary>

[Lean source](../PeriodCriterion.lean) · [Supporting files](../PeriodCriterion/)

[`Criterion.verified`](../PeriodCriterion/Theorem.lean) proves both the ordinary and
effective conclusions for an arbitrary collection of lists on open
boxes. A [list](../PeriodCriterion/Separate.lean) specifies real analytic entries and
separate rational expressions for all the coordinate derivatives.
Only the degree bound at each level enters the proof. The
dimensions and lengths are controlled by the charged graph arity.

[PeriodCriterion/Products](../PeriodCriterion/Products.lean) · [PeriodCriterion/Polynomial](../PeriodCriterion/Polynomial.lean) · [PeriodCriterion/Jets](../PeriodCriterion/Jets.lean) · [PeriodCriterion/Levels](../PeriodCriterion/Levels.lean) · [PeriodCriterion/Truncate](../PeriodCriterion/Truncate.lean) · [PeriodCriterion/Contact](../PeriodCriterion/Contact.lean) · [PeriodCriterion/Rank](../PeriodCriterion/Rank.lean) · [PeriodCriterion/Charges](../PeriodCriterion/Charges.lean) · [PeriodCriterion/Shift](../PeriodCriterion/Shift.lean) · [PeriodCriterion/Reduct](../PeriodCriterion/Reduct.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/periods.md#periodcriterion)

</details>

<a name="periodgeometry"></a>

<details>
<summary>Rational differential equations and period graphs · <code>PeriodGeometry</code></summary>

[Lean source](../PeriodGeometry.lean) · [Supporting files](../PeriodGeometry/)

The theorems in [PeriodGeometry](../PeriodGeometry.lean) turn regular
singular differential equations into graph bounds in the period
filtration Ψ. They apply simultaneously to all differentiable real
horizontal sections, including sections on disconnected open sets.
The input includes a semialgebraic restriction, a regular rational
change of parameters and a rational linear pairing. Both real and
imaginary parts of the output appear in the graph.

[PeriodGeometry/ProjectivePeriod](../PeriodGeometry/ProjectivePeriod.lean) · [PeriodGeometry/LogarithmicCover](../PeriodGeometry/LogarithmicCover.lean) · [PeriodGeometry/ResidueSheets](../PeriodGeometry/ResidueSheets.lean) · [PeriodGeometry/ValuativePeriod](../PeriodGeometry/ValuativePeriod.lean) · [PeriodAlteration/Atlas](../PeriodAlteration/Atlas.lean) · [PeriodGeometry/FuchsTest](../PeriodGeometry/FuchsTest.lean) · [PeriodGeometry/RecursiveCost](../PeriodGeometry/RecursiveCost.lean) · [PeriodGeometry/DiscRing](../PeriodGeometry/DiscRing.lean) · [PeriodGeometry/AxisPrime](../PeriodGeometry/AxisPrime.lean) · [PeriodGeometry/AxisPlace](../PeriodGeometry/AxisPlace.lean) · [PeriodGeometry/Saturation](../PeriodGeometry/Saturation.lean) · [PeriodGeometry/LocalLattice](../PeriodGeometry/LocalLattice.lean) · [PeriodGeometry/HeightOne](../PeriodGeometry/HeightOne.lean) · [PeriodGeometry/Duality](../PeriodGeometry/Duality.lean) · [PeriodGeometry/Hull](../PeriodGeometry/Hull.lean) · [PeriodGeometry/LocalFrame](../PeriodGeometry/LocalFrame.lean) · [PeriodGeometry/CommonLattice](../PeriodGeometry/CommonLattice.lean) · [PeriodGeometry/MatrixLattice](../PeriodGeometry/MatrixLattice.lean) · [PeriodGeometry/AxisEuler](../PeriodGeometry/AxisEuler.lean) · [PeriodGeometry/Picard](../PeriodGeometry/Picard.lean) · [PeriodGeometry/Fundamental](../PeriodGeometry/Fundamental.lean) · [PeriodGeometry/Indicial](../PeriodGeometry/Indicial.lean) · [PeriodGeometry/MovingLoop](../PeriodGeometry/MovingLoop.lean) · [PeriodGeometry/MatrixLog](../PeriodGeometry/MatrixLog.lean) · [PeriodGeometry/Growth](../PeriodGeometry/Growth.lean) · [PeriodGeometry/Removable](../PeriodGeometry/Removable.lean) · [PeriodGeometry/Regularize](../PeriodGeometry/Regularize.lean) · [PeriodGeometry/Sector](../PeriodGeometry/Sector.lean) · [PeriodGeometry/LocalCost](../PeriodGeometry/LocalCost.lean) · [PeriodGeometry/Incidence](../PeriodGeometry/Incidence.lean) · [PeriodGeometry/UniformCost](../PeriodGeometry/UniformCost.lean) · [PeriodGeometry/InteriorRational](../PeriodGeometry/InteriorRational.lean) · [PeriodGeometry/RealExtension](../PeriodGeometry/RealExtension.lean) · [PeriodGeometry/NilModel](../PeriodGeometry/NilModel.lean) · [PeriodGeometry/FrobeniusRule](../PeriodGeometry/FrobeniusRule.lean) · [PeriodGeometry/PrimeChain](../PeriodGeometry/PrimeChain.lean) · [PeriodGeometry/PullPrime](../PeriodGeometry/PullPrime.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/periods.md#periodgeometry)

</details>

<a name="periodalteration"></a>

<details>
<summary>Local alterations · <code>PeriodAlteration</code></summary>

[Lean source](../PeriodAlteration.lean) · [Supporting files](../PeriodAlteration/)

For every nonzero complex polynomial, `SharpPeriods.Alteration.verified` gives finite local charts with compact lifting and an exact monomial times a unit for the pullback. Section 4.6 uses quantitative versions.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/periods.md#periodalteration)

</details>

<a name="periodgaps"></a>

<details>
<summary>Alterations with elementary size bounds · <code>PeriodGaps</code></summary>

[Lean source](../PeriodGaps.lean) · [Supporting files](../PeriodGaps/)

`SharpPeriods.Alteration.Gaps.verified` in `PeriodGaps` gives both
affine and projective normal-crossing charts for an arbitrary nonzero
complex polynomial. If `32 ≤ s` and the dimension and degree are at
most `s`, the affine bound is `levelZero^[50] s` and the projective
bound is `levelZero^[53] s`. These estimates include the number of
charts, ambient dimensions, monomial orders, and the degrees and
coefficient one-norms of the implicit equations and coordinate maps.
The affine charts lift all compact sets. The projective atlas has
compact lifting sets whose good points cover the entire principal open.

[periodalteration](#periodalteration) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/periods.md#periodgaps)

</details>

<a name="periodgauges"></a>

<details>
<summary>Effective logarithmic gauges · <code>PeriodGauges</code></summary>

[Lean source](../PeriodGauges.lean) · [Supporting files](../PeriodGauges/)

In `SharpPeriods` the following estimates control gauge degrees.

- `Hermann.kernel` bounds the number and degrees of generators of a polynomial kernel over the complex numbers.
- `AlgebraicChart.Affine.Disc.localGen` and `bounded_solution` give the corresponding homogeneous and inhomogeneous results in the rational local ring at a smooth point of a chart.

[boundary](boundary.md#periodkatz) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/periods.md#periodgauges)

</details>

<a name="periodpacking"></a>

<details>
<summary>Selecting period charts at a common scale · <code>PeriodPacking</code></summary>

[Lean source](../PeriodPacking.lean) · [Supporting files](../PeriodPacking/)

Import `PeriodPacking` for the closed specification
`SharpPeriods.Packing.verified`.

`Raw` fixes the polynomial equations and rational projection of each
label. The local logarithmic model can vary over that label. The
estimates use individual coefficients, point evaluations and
reciprocal bounds on the lifted closed polydisc of radius 16.

[periodgauges](#periodgauges) · [PeriodWitness/Theorem](../PeriodWitness/Theorem.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/periods.md#periodpacking)

</details>

## Continuing a scalar branch

[Continuation on a principal open](#periodcontinuation) begins with a differential system. [Extension across exceptional loci](#periodetale) allows cuts that meet the excluded set. The last two notes describe the geometric data needed for definability on a stratum.

<a name="periodcontinuation"></a>

<details>
<summary>Single-valued outputs of flat systems · <code>PeriodContinuation</code></summary>

[Lean source](../PeriodContinuation.lean) · [Supporting files](../PeriodContinuation/)

[`Continuation.verified`](../PeriodContinuation/Criteria.lean) gives uniform bounds on
a principal algebraic open. The alternatives are a logarithmic
extension with the stated residue condition, a tame transverse
model, and arithmetic nilpotence. A Fuchs condition suffices
for the transverse alternative.

[PeriodContinuation/Paths](../PeriodContinuation/Paths.lean) · [PeriodContinuation/Components](../PeriodContinuation/Components.lean) · [PeriodContinuation/Constants](../PeriodContinuation/Constants.lean) · [PeriodContinuation/Readout](../PeriodContinuation/Readout.lean) · [PeriodContinuation/Cover](../PeriodContinuation/Cover.lean) · [PeriodContinuation/Language](../PeriodContinuation/Language.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/periods.md#periodcontinuation)

</details>

<a name="periodpoint"></a>

<details>
<summary>The function field of an implicit chart · <code>PeriodPoint</code></summary>

[Lean source](../PeriodPoint.lean) · [Supporting files](../PeriodPoint/)

`SharpPeriods.Point.verified` constructs the finite field of the chart, its parameter derivatives and admissibility of transported graphs for several intrinsic classes of rational equations.

[periodgeneral](#periodgeneral) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/periods.md#periodpoint)

</details>

<a name="periodetale"></a>

<details>
<summary>Removing an exceptional locus in period continuation · <code>PeriodEtale</code></summary>

[Lean source](../PeriodEtale.lean) · [Supporting files](../PeriodEtale/)

[`Etale.unrestricted`](../PeriodEtale/Unrestricted.lean) extends graph definability
from one nonempty principal open in the coordinates to every
semialgebraic cut of a smooth étale stratum. The equation must be
flat and holomorphic on that stratum. The real incidence of the
stratum must be semialgebraic. The hypothesis on the principal open
includes arbitrary auxiliary parameters and rational pairings.

[PeriodEtale/Window](../PeriodEtale/Window.lean) · [PeriodEtale/Unique](../PeriodEtale/Unique.lean) · [PeriodEtale/Covering](../PeriodEtale/Covering.lean) · [PeriodEtale/Homotopy](../PeriodEtale/Homotopy.lean) · [PeriodEtale/Hardt](../PeriodEtale/Hardt.lean) · [PeriodEtale/Contract](../PeriodEtale/Contract.lean) · [PeriodEtale/Principal](../PeriodEtale/Principal.lean) · [PeriodEtale/Extend](../PeriodEtale/Extend.lean) · [PeriodEtale/Transport](../PeriodEtale/Transport.lean) · [PeriodEtale/Evaluate](../PeriodEtale/Evaluate.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/periods.md#periodetale)

</details>

<a name="periodbundle"></a>

<details>
<summary>Definability from local logarithmic extensions · <code>PeriodBundle</code></summary>

[Lean source](../PeriodBundle.lean) · [Supporting files](../PeriodBundle/)

`SharpPeriods.Bundle.verified` collects the compactness, local monodromy, covering and graph conclusions. The graph has the real and imaginary parts of every component, with the branch domain included in the parameter relation.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/periods.md#periodbundle)

</details>

<a name="periodgeneral"></a>

<details>
<summary>Period graphs in intermediate languages · <code>PeriodGeneral</code></summary>

[Lean source](../PeriodGeneral.lean) · [Supporting files](../PeriodGeneral/)

`SharpPeriods.General.verified` gives unrestricted graph definability and a single quantitative sharp filtration for intermediate languages.

`Readout` applies the extension through exceptional faces from [`PeriodEtale`](#periodetale). The actual semialgebraic cut may lie entirely above a zero of the denominator used for restriction of scalars.

[periodbundle](#periodbundle) · [periodrealized](#periodrealized) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/periods.md#periodgeneral)

</details>

## Equations of projective families

Work from [a smooth projective scheme](#periodsmoothprojective) to closed subschemes and pairs in common coordinates. For a reducible pair, check the smoothness assumptions on the [intersection representatives](#periodreducible).

<a name="periodsmoothprojective"></a>

<details>
<summary>Smooth projective schemes and their differential equations · <code>PeriodSmoothProjective</code></summary>

[Lean source](../PeriodSmoothProjective.lean) · [Supporting files](../PeriodSmoothProjective/)

Let a field algebra be graded in nonnegative degrees and generated by
finitely many named elements of degree one. Use Mathlib's projective
scheme for the grading. The geometric assumption in
`SharpPeriods.SmoothProj.geometric` is smoothness of the structure
morphism to the spectrum of the field.

[PeriodSmoothProjective/Coframes](../PeriodSmoothProjective/Coframes.lean) · [PeriodSmoothProjective/Cover](../PeriodSmoothProjective/Cover.lean) · [PeriodSmoothProjective/Localize](../PeriodSmoothProjective/Localize.lean) · [PeriodSmoothProjective/Intersections](../PeriodSmoothProjective/Intersections.lean) · [PeriodSmoothProjective/Scheme](../PeriodSmoothProjective/Scheme.lean) · [PeriodSmoothProjective/Graded](../PeriodSmoothProjective/Graded.lean) · [PeriodSmoothProjective/Geometry](../PeriodSmoothProjective/Geometry.lean) · [PeriodSmoothProjective/Connection](../PeriodSmoothProjective/Connection.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/periods.md#periodsmoothprojective)

</details>

<a name="periodproj"></a>

<details>
<summary>Projective charts and finite cohomology · <code>PeriodProj</code></summary>

[Lean source](../PeriodProj.lean) · [Supporting files](../PeriodProj/)

For a commutative base ring $A$ and a family $p$ in an $A$-algebra, take
the subalgebra of the localization at a product of coordinates generated
by the ratios $p_i/p_j$ with $j$ among the inverted coordinates. This
defines the chart on each nonempty intersection. All the results are
in `SharpPeriods.Proj`.

[PeriodProj/Overlaps](../PeriodProj/Overlaps.lean) · [PeriodProj/Standard](../PeriodProj/Standard.lean) · [PeriodProj/Naturality](../PeriodProj/Naturality.lean) · [PeriodProj/Finiteness](../PeriodProj/Finiteness.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/periods.md#periodproj)

</details>

<a name="periodsheaves"></a>

<details>
<summary>Coherent modules in projective coordinates · <code>PeriodSheaves</code></summary>

[Lean source](../PeriodSheaves.lean) · [Supporting files](../PeriodSheaves/)

`SharpPeriods.Sheaves.verified` proves finiteness of all Čech cohomology classes over a Noetherian coefficient ring for normalized affine coordinate charts.

`Extension` extends an individual section on an intersection after multiplication by a power of the homogeneous coordinate product.

[periodcoherent](#periodcoherent) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/periods.md#periodsheaves)

</details>

<a name="periodcoherent"></a>

<details>
<summary>Projective cohomology in each twist · <code>PeriodCoherent</code></summary>

[Lean source](../PeriodCoherent.lean) · [Supporting files](../PeriodCoherent/)

Let $A$ be a Noetherian commutative ring and $M$ a module over
its polynomial ring in finitely many variables. Suppose the
integer degree pieces of $M$ have a finite set of homogeneous
generators. [`SharpPeriods.Coherent.Pieces.projective`](../PeriodCoherent/Projective.lean)
proves finite generation over $A$ of the cohomology of the
unaugmented Čech complex at each integer twist $c$.

[PeriodKoszul/Index](../PeriodKoszul/Index.lean) · [PeriodCoherent/Sections](../PeriodCoherent/Sections.lean) · [PeriodCoherent/Rows](../PeriodCoherent/Rows.lean) · [PeriodCoherent/Elimination](../PeriodCoherent/Elimination.lean) · [PeriodCoherent/Normal](../PeriodCoherent/Normal.lean) · [PeriodCoherent/Free](../PeriodCoherent/Free.lean) · [PeriodCoherent/Syzygies](../PeriodCoherent/Syzygies.lean) · [PeriodCoherent/Presentation](../PeriodCoherent/Presentation.lean) · [PeriodCoherent/Shifting](../PeriodCoherent/Shifting.lean) · [PeriodCoherent/Augmentation](../PeriodCoherent/Augmentation.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/periods.md#periodcoherent)

</details>

<a name="periodprojectivepair"></a>

<details>
<summary>Smooth pairs in compatible projective coordinates · <code>PeriodProjectivePair</code></summary>

[Lean source](../PeriodProjectivePair.lean) · [Supporting files](../PeriodProjectivePair/)

`SharpPeriods.SmoothProj.Pair.common_exists` takes a finite family
of graded coordinate algebras with the same named slots. It chooses
one list of homogeneous polynomials whose principal opens cover
each member and are standard smooth there. A basic chart may be empty
on some members. It suffices that the original basic charts on each
member be smooth. `Common.ofSchemes` derives this condition from
degree-one generators and smoothness of the original scheme morphisms.

[PeriodProjectivePair/Products](../PeriodProjectivePair/Products.lean) · [PeriodProjectivePair/Choice](../PeriodProjectivePair/Choice.lean) · [PeriodProjectivePair/ChartMaps](../PeriodProjectivePair/ChartMaps.lean) · [PeriodProjectivePair/Graded](../PeriodProjectivePair/Graded.lean) · [PeriodProjectivePair/Scheme](../PeriodProjectivePair/Scheme.lean) · [PeriodProjectivePair/Family](../PeriodProjectivePair/Family.lean) · [PeriodProjectivePair/Intrinsic](../PeriodProjectivePair/Intrinsic.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/periods.md#periodprojectivepair)

</details>

<a name="periodclosedprojective"></a>

<details>
<summary>Gauss–Manin systems for smooth closed subschemes · <code>PeriodClosedProjective</code></summary>

[Lean source](../PeriodClosedProjective.lean) · [Supporting files](../PeriodClosedProjective/)

Use a smooth projective scheme with homogeneous coordinates
generating its graded algebra in degree one. The input is a finite
list of closed immersions into this scheme, smooth over the field,
and an ordered incidence diagram of maps commuting with the
immersions. A pair can use the identity for the ambient member
and the given closed immersion for the marked member. No homogeneous
ideals or independent projective presentations of the members
are required. For the usual projective space,
[`projective_space`](../PeriodClosedProjective/ProjectiveSpace.lean) discharges the
smoothness assumption on the ambient scheme.

[PeriodClosedProjective/Pullback](../PeriodClosedProjective/Pullback.lean) · [PeriodClosedProjective/Atlas](../PeriodClosedProjective/Atlas.lean) · [PeriodClosedProjective/Choose](../PeriodClosedProjective/Choose.lean) · [PeriodClosedProjective/ChartChange](../PeriodClosedProjective/ChartChange.lean) · [PeriodClosedProjective/Smooth](../PeriodClosedProjective/Smooth.lean) · [PeriodClosedProjective/Diagram](../PeriodClosedProjective/Diagram.lean) · [PeriodClosedProjective/Equation](../PeriodClosedProjective/Equation.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/periods.md#periodclosedprojective)

</details>

<a name="periodreducible"></a>

<details>
<summary>Singular projective pairs with smooth intersection representatives · <code>PeriodReducible</code></summary>

[Lean source](../PeriodReducible.lean) · [Supporting files](../PeriodReducible/) · `SharpPeriods.Reducible`

Take two closed subschemes of a smooth projective scheme over a
field of characteristic zero containing ℂ. The morphism of the pair
commutes with their embeddings. Give the ambient projective scheme
by a graded ring generated by finitely many elements of degree one.
The ground field has a system of differential coordinates.

[PeriodReducible/Independent](../PeriodReducible/Independent.lean) · [boundary](boundary.md#periodmixed) · [periodgenericcover](#periodgenericcover) · [PeriodReducible/ClosedSupports](../PeriodReducible/ClosedSupports.lean) · [PeriodReducible/Locus](../PeriodReducible/Locus.lean) · [PeriodReducible/Theorem](../PeriodReducible/Theorem.lean) · [PeriodReducible/Equation](../PeriodReducible/Equation.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/periods.md#periodreducible)

</details>

<a name="periodproper"></a>

<details>
<summary>Arithmetic of smooth projective connecting maps · <code>PeriodProper</code></summary>

[Lean source](../PeriodProper.lean) · [Supporting files](../PeriodProper/)

`SharpPeriods.Proper.verified` gives finite dimension, arithmetic nilpotence in suitable integral models, and unrestricted graph definability for a smooth projective diagram. The arithmetic result holds for differential subquotients and every chosen basis.

[periodsheaves](#periodsheaves) · [periodgeneral](#periodgeneral) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/periods.md#periodproper)

</details>

<a name="periodfiltered"></a>

<details>
<summary>Finite projective diagrams · <code>PeriodFiltered</code></summary>

[Lean source](../PeriodFiltered.lean) · [Supporting files](../PeriodFiltered/)

The declarations are in `SharpPeriods.Filtered`. Import `PeriodFiltered`
for `verified` and its closed statement `Claims`.

`Levels.origin` and `Blocks.origin` pass from geometric connecting
modules of separate columns to the connecting module of a filtered
complex. A relation on cohomology keeps track
of representatives with zero preceding columns.

[periodcartan](#periodcartan) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/periods.md#periodfiltered)

</details>

<a name="periodgenericcover"></a>

<details>
<summary>Geometric origin on any affine cover of a projective pair · <code>PeriodGenericCover</code></summary>

[Lean source](../PeriodGenericCover.lean) · [Supporting files](../PeriodGenericCover/)

Over the function field of an implicit complex semialgebraic patch, embed a closed pair in a smooth projective scheme. Impose the support tests in degree $k$ on the space and degree $k-1$ on the marking, omitting the latter for $k=0$. On any finite affine cover, [GenericCover.verified](../PeriodGenericCover.lean) gives a finite rank connection of geometric origin.

[PeriodGenericCover/Degree](../PeriodGenericCover/Degree.lean) · [PeriodGenericCover/Arrangement](../PeriodGenericCover/Arrangement.lean) · [PeriodGenericCover/LowDegree](../PeriodGenericCover/LowDegree.lean) · [PeriodGenericCover/Points](../PeriodGenericCover/Points.lean) · [boundary](boundary.md#periodmixed) · [periodcovariant](#periodcovariant) · [PeriodGenericCover/Intrinsic](../PeriodGenericCover/Intrinsic.lean) · [PeriodGenericCover/RelativeOpens](../PeriodGenericCover/RelativeOpens.lean) · [PeriodGenericCover/Independence](../PeriodGenericCover/Independence.lean) · [PeriodGenericCover/Theorem](../PeriodGenericCover/Theorem.lean) · [PeriodGenericCover/Diagonal](../PeriodGenericCover/Diagonal.lean) · [periodreducible](#periodreducible) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/periods.md#periodgenericcover)

</details>

## Arithmetic of Gauss–Manin equations

Trace [nilpotence in integral models](#periodspread) from relative de Rham cochains through diagrams and subquotients. The [curve test](#periodintegraltraits) connects this arithmetic input to regularity. The Frobenius argument supplies rationality without a denominator estimate.

<a name="periodgauss"></a>

<details>
<summary>Arithmetic of relative de Rham cochains · <code>PeriodGauss</code></summary>

[Lean source](../PeriodGauss.lean) · [Supporting files](../PeriodGauss/)

`SharpPeriods.Gauss.verified` collects results on coordinate lifts, global nilpotence and analytic definability above a principal open.

`Coordinates.Smooth.lift` constructs commuting lifts directly in a standard smooth polynomial presentation. In any of the integral étale coordinate rings covered by `Coordinates.Ordinary`, an ordinary coordinate derivative iterated a prime number of times is divisible by that prime.

[perioddescent](#perioddescent) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/periods.md#periodgauss)

</details>

<a name="periodcartan"></a>

<details>
<summary>Gauss–Manin cohomology on finite algebraic diagrams · <code>PeriodCartan</code></summary>

[Lean source](../PeriodCartan.lean) · [Supporting files](../PeriodCartan/)

`SharpPeriods.Cartan.verified` gives arithmetic nilpotence for differential subquotients of the relative de Rham cohomology described here. Together with restriction of scalars and the Katz argument, it yields graph definability on a principal open of an étale patch.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/periods.md#periodcartan)

</details>

<a name="perioddiagramkatz"></a>

<details>
<summary>Arithmetic of diagram Gauss–Manin equations · <code>PeriodDiagramKatz</code></summary>

[Lean source](../PeriodDiagramKatz.lean) · [Supporting files](../PeriodDiagramKatz/)

[Ordinary](../PeriodDiagramKatz/Ordinary.lean) passes from ordinary geometric diagrams to arithmetic connection matrices. [Origin](../PeriodDiagramKatz/Origin.lean) gives the corresponding local frames of an algebraic bundle.

[`DiagramKatz.verified`](../PeriodDiagramKatz.lean) includes the arithmetic statement and definability of local solution matrices after reduction of the diagram. These are qualitative statements with no estimate for the size of the diagram.

</details>

<a name="periodspread"></a>

<details>
<summary>From smooth charts to arithmetic nilpotence · <code>PeriodSpread</code></summary>

[Lean source](../PeriodSpread.lean) · [Supporting files](../PeriodSpread/)

`SharpPeriods.Spread.verified` supplies commuting derivatives on the geometric base, arithmetic nilpotence of de Rham subquotients and the principal-open graph theorem. It removes the ring-of-definition, lift, transition coframe, curvature and prime-divisibility hypotheses from the explicit cochain construction.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/periods.md#periodspread)

</details>

<a name="perioddescent"></a>

<details>
<summary>Restriction of scalars for arithmetic differential modules · <code>PeriodDescent</code></summary>

[Lean source](../PeriodDescent.lean) · [Supporting files](../PeriodDescent/)

`SharpPeriods.Descent.verified` collects arithmetic descent, realization on an ordinary principal open, and period graph definability on a smooth algebraic stratum above such an open.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/periods.md#perioddescent)

</details>

<a name="periodintegralmodels"></a>

<details>
<summary>Integral models on smooth charts · <code>PeriodIntegralModels</code></summary>

[Lean source](../PeriodIntegralModels.lean) · [Supporting files](../PeriodIntegralModels/)

`SharpPeriods.IntegralModels.verified` proves an algebraic saturation theorem and obtains integral coordinate models on entire affine charts of a smooth complex scheme from `WeylKatz.Bundle.Global`. The arithmetic condition is given on the function fields of the components. A curve can lie inside a proper closed subset, so passing only to the generic points of the charts would leave such curves untreated.

[periodintegraltraits](#periodintegraltraits) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/periods.md#periodintegralmodels)

</details>

<a name="periodintegraltraits"></a>

<details>
<summary>The curve test from arithmeticity · <code>PeriodIntegralTraits</code></summary>

[Lean source](../PeriodIntegralTraits.lean) · [Supporting files](../PeriodIntegralTraits/)

`SharpPeriods.IntegralTraits.rational` proves `AlgebraicBundle.Rational F` from `WeylKatz.Bundle.Global F` on a smooth complex scheme. `origin` gives the result for the specified geometric origins. `factor` transfers rationality and definability of frames to a regular-singular connection whose local solutions are a subquotient of those of F. `verified` includes the curve test directly for commuting coordinate equations over an affine complex algebra with a common integral model.

[boundary](boundary.md#periodkatz) · [periodintegralmodels](#periodintegralmodels) · [periodrationaltransport](#periodrationaltransport) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/periods.md#periodintegraltraits)

</details>

<a name="periodsplit"></a>

<details>
<summary>Frobenius and rationality · <code>PeriodSplit</code></summary>

[Lean source](../PeriodSplit.lean) · [Supporting files](../PeriodSplit/)

`SharpPeriods.Split.verified` contains both specialization theorems
for a finitely generated subring of an arbitrary characteristic-zero
field.

- `specialize` preserves a specified nonzero element in some field
  specialization at each sufficiently large prime. `specialize_large`
  allows any prescribed lower bound on the prime.
- `rational` gives a rational value for any element fixed by every
  residual Frobenius at all sufficiently large primes.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/periods.md#periodsplit)

</details>

## Constructing a regular bundle on the stratum

A realization on a dense open leaves points of the prescribed stratum untreated. Follow the passage from [full affine charts](#periodgeometricaffine) to [the global bundle](#periodgeometricglobal). Compare different regular realizations via their Betti identifications.

<a name="periodgeometricdirect"></a>

<details>
<summary>Geometric equations on strata · <code>PeriodGeometricDirect</code></summary>

[Lean source](../PeriodGeometricDirect.lean) · [Supporting files](../PeriodGeometricDirect/)

[Diagrams](../PeriodGeometricDirect/Diagrams.lean) and [Realize](../PeriodGeometricDirect/Realize.lean) place the relative Betti system in algebraic frames on a finite stratification. [Degrees](../PeriodGeometricDirect/Degrees.lean) treats all cohomological degrees. [Equation](../PeriodGeometricDirect/Equation.lean) proves the Gauss–Manin comparison and [Spheres](../PeriodGeometricDirect/Spheres.lean) realizes the sphere periods used in the converse inclusion.

The statements enter [`GeometricComparison.verified`](../PeriodGeometricComparison/Theorem.lean).

</details>

<a name="periodgeometricaffine"></a>

<details>
<summary>Algebraic realizations on a full affine chart · <code>PeriodGeometricAffine</code></summary>

[Lean source](../PeriodGeometricAffine.lean) · [Supporting files](../PeriodGeometricAffine/)

[`verified`](../PeriodGeometricAffine/Theorem.lean) supplies a globally nilpotent flat bundle and a comparison with parallel transport around **every** point of a smooth stratum of relative Betti cohomology.

[PeriodGeometricAffine/Chart](../PeriodGeometricAffine/Chart.lean) · [PeriodGeometricAffine/Extend](../PeriodGeometricAffine/Extend.lean) · [PeriodGeometricAffine/Integral](../PeriodGeometricAffine/Integral.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/periods.md#periodgeometricaffine)

</details>

<a name="periodgeometricglue"></a>

<details>
<summary>Arithmetic realization from local comparisons · <code>PeriodGeometricGlue</code></summary>

[Lean source](../PeriodGeometricGlue.lean) · [Supporting files](../PeriodGeometricGlue/)

`SharpPeriods.GeometricGlue.verified` constructs a finite locally free algebraic connection on the entire smooth complex base of a `GeometricPeriods.Pair`. Its analytic solutions identify with the transported relative cycles. The image has any prescribed cohomological shift, and the connection satisfies `WeylKatz.Bundle.Global`.

[PeriodGeometricGlue/Regions](../PeriodGeometricGlue/Regions.lean) · [PeriodGeometricGlue/Transitions](../PeriodGeometricGlue/Transitions.lean) · [PeriodGeometricGlue/Coordinates](../PeriodGeometricGlue/Coordinates.lean) · [PeriodGeometricGlue/Sheaf](../PeriodGeometricGlue/Sheaf.lean) · [PeriodGeometricGlue/Trivializations](../PeriodGeometricGlue/Trivializations.lean) · [PeriodGeometricGlue/Probes](../PeriodGeometricGlue/Probes.lean) · [PeriodGeometricGlue/Pairings](../PeriodGeometricGlue/Pairings.lean) · [PeriodGeometricGlue/Differentiation](../PeriodGeometricGlue/Differentiation.lean) · [PeriodGeometricGlue/Connection](../PeriodGeometricGlue/Connection.lean) · [PeriodGeometricGlue/Arithmetic](../PeriodGeometricGlue/Arithmetic.lean) · [PeriodGeometricGlue/Transport](../PeriodGeometricGlue/Transport.lean) · [PeriodGeometricGlue/Theorem](../PeriodGeometricGlue/Theorem.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/periods.md#periodgeometricglue)

</details>

<a name="periodgeometricglobal"></a>

<details>
<summary>A Gauss–Manin bundle on the prescribed stratum · <code>PeriodGeometricGlobal</code></summary>

[Lean source](../PeriodGeometricGlobal.lean) · [Supporting files](../PeriodGeometricGlobal/)

Start with a complex algebraic pair on a smooth stratum where the relative Betti comparisons are stable. The total space and the marking may be singular. The marking is closed.

[PeriodGeometricGlobal/Image](../PeriodGeometricGlobal/Image.lean) · [periodgeometricaffine](#periodgeometricaffine) · [periodgeometricglue](#periodgeometricglue) · [PeriodGeometricGlobal/Theorem](../PeriodGeometricGlobal/Theorem.lean) · [PeriodGeometricGlobal/Language](../PeriodGeometricGlobal/Language.lean) · [PeriodTheorem11](../PeriodTheorem11.lean) · [periodgeometriclanguage](#periodgeometriclanguage) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/periods.md#periodgeometricglobal)

</details>

<a name="periodgeometriccomparison"></a>

<details>
<summary>Comparison of regular realizations · <code>PeriodGeometricComparison</code></summary>

[Lean source](../PeriodGeometricComparison.lean) · [Supporting files](../PeriodGeometricComparison/)

[Dense](../PeriodGeometricComparison/Dense.lean), [Identify](../PeriodGeometricComparison/Identify.lean) and [Regular](../PeriodGeometricComparison/Regular.lean) use the geometric Gauss–Manin equations on dense charts. [Unique](../PeriodGeometricComparison/Unique.lean) constructs the unique algebraic comparison respecting flat Betti identifications. [Choice](../PeriodGeometricComparison/Choice.lean) shows the independence of the algebraic readings.

[Theorem](../PeriodGeometricComparison/Theorem.lean) proves `GeometricComparison.verified`. See [global realization](#periodgeometricglobal) for existence on an entire stratum and [scalar generators](#periodgeometriclanguage) for the language of Theorem 1.1.

</details>

<a name="periodarithmeticopen"></a>

<details>
<summary>Testing arithmeticity on a dense open · <code>PeriodArithmeticOpen</code></summary>

[Lean source](../PeriodArithmeticOpen.lean) · [Supporting files](../PeriodArithmeticOpen/)

`SharpPeriods.ArithmeticOpen.verified` includes the equivalence between global nilpotence of a flat bundle on a smooth complex scheme and existence of one arithmetic chart containing each generic point. An affine cover of a dense open with such charts suffices. If the local solution sheaves of two bundles are isomorphic and the first is globally nilpotent, regular singularity of the second is equivalent to its global nilpotence.

[periodrationalmorphism](#periodrationalmorphism) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/periods.md#periodarithmeticopen)

</details>

<a name="periodarithmeticpullback"></a>

<details>
<summary>Comparing local systems on a dense open · <code>PeriodArithmeticPullback</code></summary>

[Lean source](../PeriodArithmeticPullback.lean) · [Supporting files](../PeriodArithmeticPullback/)

`SharpPeriods.ArithmeticPullback.verified` takes a dense open immersion of smooth complex schemes, a globally nilpotent algebraic bundle on the source and a regular-singular algebraic bundle on the target. A pointwise isomorphism on the complex duals that preserves local continuation along every continuous path on the source suffices. The target bundle is then globally nilpotent and has rational exponents and definable frames everywhere.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/periods.md#periodarithmeticpullback)

</details>

<a name="periodaffinearithmetic"></a>

<details>
<summary>Arithmetic comparison on affine charts · <code>PeriodAffineArithmetic</code></summary>

[Lean source](../PeriodAffineArithmetic.lean) · [Supporting files](../PeriodAffineArithmetic/)

`SharpPeriods.AffineArithmetic.verified` tests an algebraic connection on a smooth complex scheme against arithmetic realizations over a cover of a dense open. The target connection is assumed regular singular on the scheme. Each comparison is an isomorphism of the local solutions on the spectrum of a chart ring. The arithmetic realization and the comparison can vary from chart to chart and need no gluing data. The conclusion is global nilpotence, rational exponents and definable frames on the entire scheme.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/periods.md#periodaffinearithmetic)

</details>

<a name="periodarithmeticcomparison"></a>

<details>
<summary>Comparing the realizations of a Betti sheaf · <code>PeriodArithmeticComparison</code></summary>

[Lean source](../PeriodArithmeticComparison.lean) · [Supporting files](../PeriodArithmeticComparison/)

`SharpPeriods.ArithmeticComparison.common` takes two comparisons of the same Betti germs with the horizontal cohomology germs of two algebraic bundles. Dualizing identifies their entire sheaves of horizontal solutions. `sheaves` starts instead with an isomorphism of the actual sheaves of horizontal cohomology.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/periods.md#periodarithmeticcomparison)

</details>

## Removing apparent poles

Start with [a generic realization of relative cycles](#periodapparentperiods). The arc and frame results test meromorphic extension across the divisor. The lattice results give a finite module on the chart with the prescribed localized connection.

<a name="periodapparentperiods"></a>

<details>
<summary>Relative cycles and apparent poles · <code>PeriodApparentPeriods</code></summary>

[Lean source](../PeriodApparentPeriods.lean) · [Supporting files](../PeriodApparentPeriods/)

`SharpPeriods.ApparentPeriods.verified` gives a finite differential lattice from a generic arithmetic free realization of the relative cycles of a `GeometricPeriods.Pair`. The stable family is defined on a smooth scheme. The free realization need only live on a principal dense open of a coframed smooth affine scheme mapping to that base.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/periods.md#periodapparentperiods)

</details>

<a name="periodapparentcomplement"></a>

<details>
<summary>Paths in the complement of a divisor · <code>PeriodApparentComplement</code></summary>

[Lean source](../PeriodApparentComplement.lean) · [Supporting files](../PeriodApparentComplement/)

`SharpPeriods.ApparentComplement.verified` proves density and local path lifting for the map on complex points of a principal open in a smooth affine scheme with exact differential coordinates. The defining function must be a nonzerodivisor. The map need not be surjective. Given a neighborhood of a base point, any two points above a sufficiently small neighborhood can be joined above the original neighborhood.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/periods.md#periodapparentcomplement)

</details>

<a name="periodapparentdivisor"></a>

<details>
<summary>Transverse equations for a principal open subset · <code>PeriodApparentDivisor</code></summary>

[Lean source](../PeriodApparentDivisor.lean) · [Supporting files](../PeriodApparentDivisor/)

`SharpPeriods.ApparentDivisor.verified` proves `Claims` on a smooth complex affine algebra with exact differential coordinates. Inside the open subset defined by a nonzerodivisor, one can choose a principal dense open whose defining equation is transverse in a finite spanning family of constant coordinate directions. `poly_shrink` gives the equation as a polynomial in the coordinates.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/periods.md#periodapparentdivisor)

</details>

<a name="periodapparentarcs"></a>

<details>
<summary>Selecting transverse arcs · <code>PeriodApparentArcs</code></summary>

[Lean source](../PeriodApparentArcs.lean) · [Supporting files](../PeriodApparentArcs/)

`SharpPeriods.ApparentArcs.verified` constructs a punctured complex disc in a principal open of a smooth complex affine scheme. The base point can be on its boundary. The curve lies over any given neighborhood of that point and has the prescribed constant velocity in differential coordinates. The directional derivative of an equation vanishing on the excluded locus must be nonzero at the point.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/periods.md#periodapparentarcs)

</details>

<a name="periodapparentlink"></a>

<details>
<summary>Unique continuation of a cycle comparison · <code>PeriodApparentLink</code></summary>

[Lean source](../PeriodApparentLink.lean) · [Supporting files](../PeriodApparentLink/)

`SharpPeriods.ApparentLink.verified` extends a partial identification of the cycle system with a flat bundle along a continuous dense map having the local path-lifting property of `ConnectedLift`. The partial identification must take every local flat cycle section to a horizontal section along paths in the source. The conclusion gives a unique `Link` agreeing with the partial identification at every point of the source.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/periods.md#periodapparentlink)

</details>

<a name="periodapparentframes"></a>

<details>
<summary>Local horizontal triviality at apparent singularities · <code>PeriodApparentFrames</code></summary>

[Lean source](../PeriodApparentFrames.lean) · [Supporting files](../PeriodApparentFrames/)

`SharpPeriods.ApparentFrames.verified` constructs a coherent differential lattice extending a free affine flat connection. The base has exact differential coordinates and the given connection is defined on a principal dense open with its own coframe. Its horizontal solutions have definable graphs on semialgebraic restrictions. `arithmetic` obtains this definability from generic global nilpotence.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/periods.md#periodapparentframes)

</details>

<a name="periodapparentmeromorphic"></a>

<details>
<summary>Meromorphic frames on curves · <code>PeriodApparentMeromorphic</code></summary>

[Lean source](../PeriodApparentMeromorphic.lean) · [Supporting files](../PeriodApparentMeromorphic/)

`SharpPeriods.ApparentMeromorphic.verified` produces a finite extension of a localized connection from meromorphic fundamental matrices on transverse arcs. The conclusion includes flatness and identification of the localization with the original system.

[curves](curves.md#periodcurvecomparison) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/periods.md#periodapparentmeromorphic)

</details>

<a name="periodapparentlattice"></a>

<details>
<summary>Finite differential lattices · <code>PeriodApparentLattice</code></summary>

[Lean source](../PeriodApparentLattice.lean) · [Supporting files](../PeriodApparentLattice/)

`SharpPeriods.ApparentLattice.verified` gives a finite module with flat connection on the base algebra whose localization is the prescribed free flat system. It assumes exact differential coordinates, a smooth complex base algebra and a principal localization at a nonzerodivisor. Its remaining hypothesis `Apparent` is a pointwise condition on jets of numerators. This module proves the algebraic part of the construction.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/periods.md#periodapparentlattice)

</details>

<a name="periodverygeneral"></a>

<details>
<summary>Countable tests on affine varieties · <code>PeriodVeryGeneral</code></summary>

[Lean source](../PeriodVeryGeneral.lean) · [Supporting files](../PeriodVeryGeneral/)

`SharpPeriods.VeryGeneral.verified` proves `Claims` over an uncountable algebraically closed field. For a countable sequence of countable sets of functions on an affine variety, pointwise eventual vanishing implies eventual uniform vanishing in the reduced coordinate ring. The ambient algebra may have nilpotents.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/periods.md#periodverygeneral)

</details>

<a name="periodtensorconnection"></a>

<details>
<summary>Differential lattices as flat sheaves · <code>PeriodTensorConnection</code></summary>

[Lean source](../PeriodTensorConnection.lean) · [Supporting files](../PeriodTensorConnection/)

[`verified`](../PeriodTensorConnection/Theorem.lean) states projectivity and the extension on a principal open. A lattice consists of a finite module with a flat connection and a specified horizontal identification of its localization with the original free module.

[PeriodTensorConnection/Projective](../PeriodTensorConnection/Projective.lean) · [PeriodTensorConnection/Split](../PeriodTensorConnection/Split.lean) · [PeriodTensorConnection/Model](../PeriodTensorConnection/Model.lean) · [PeriodTensorConnection/Compare](../PeriodTensorConnection/Compare.lean) · [PeriodTensorConnection/Arithmetic](../PeriodTensorConnection/Arithmetic.lean) · [PeriodTensorConnection/Values](../PeriodTensorConnection/Values.lean) · [PeriodTensorConnection/Horizontal](../PeriodTensorConnection/Horizontal.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/periods.md#periodtensorconnection)

</details>

## Algebraizing sections and maps

[Rationality on a principal open](#periodrationalfunctions) is a statement about holomorphic functions with definable graphs. Interpolation on étale fibers extends the argument to sections. Check the assumptions on the frames in the [result for maps of solution sheaves](#periodrationalmorphism).

<a name="periodrationalfunctions"></a>

<details>
<summary>Rationality of definable holomorphic functions on a principal open · <code>PeriodRationalFunctions</code></summary>

[Lean source](../PeriodRationalFunctions.lean) · [Supporting files](../PeriodRationalFunctions/)

`SharpPeriods.RationalFunctions.verified` proves that a holomorphic scalar function with definable graph on a principal open of complex affine space agrees there with a rational function. Definability uses the box language `Boxes.Leaves`. The precise output is a polynomial identity after multiplication by a nonzero polynomial. That polynomial can vanish at some points of the open set. No bound on its degree is asserted.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/periods.md#periodrationalfunctions)

</details>

<a name="periodrationaletale"></a>

<details>
<summary>Interpolating on the fibers of an étale chart · <code>PeriodRationalEtale</code></summary>

[Lean source](../PeriodRationalEtale.lean) · [Supporting files](../PeriodRationalEtale/)

`SharpPeriods.RationalEtale.verified` proves simultaneous interpolation on the geometric fibers of any affine étale map to complex affine space. All fibers have finitely many points. On a principal dense open of the target, the same finite list of regular functions restricts to a basis of all scalar functions on each fiber. The source need not be a domain or a finite algebra over the base.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/periods.md#periodrationaletale)

</details>

<a name="periodrationalsections"></a>

<details>
<summary>Algebraicity of holomorphic sections on an étale chart · <code>PeriodRationalSections</code></summary>

[Lean source](../PeriodRationalSections.lean) · [Supporting files](../PeriodRationalSections/)

`SharpPeriods.RationalSections.verified` proves generic algebraicity of holomorphic scalar functions with box-definable graphs on an affine étale chart. For a horizontal vector satisfying a linear differential system with regular coefficients on a smooth chart, it constructs a unique regular algebraic vector solving the same equations on the whole chart. The statement includes disconnected charts. It gives no effective degree bound.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/periods.md#periodrationalsections)

</details>

<a name="periodrationalmorphism"></a>

<details>
<summary>Algebraization of morphisms of solution sheaves · <code>PeriodRationalMorphism</code></summary>

[Lean source](../PeriodRationalMorphism.lean) · [Supporting files](../PeriodRationalMorphism/)

`SharpPeriods.RationalMorphism.verified` gives full faithfulness for flat algebraic bundles with definable frames on a smooth complex scheme. The solution spaces here are duals, so a map of horizontal solution sheaves from F to G gives a unique morphism from the algebraic sheaf of G to that of F. It intertwines their flat connections on every affine open. `regular_iso` takes a rational connection, a regular-singular one and an isomorphism of their solution sheaves and recovers a unique algebraic isomorphism in the reverse direction.

[periodrationalsections](#periodrationalsections) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/periods.md#periodrationalmorphism)

</details>

<a name="periodrationaltransport"></a>

<details>
<summary>Algebraic comparison of horizontal dual local systems · <code>PeriodRationalTransport</code></summary>

[Lean source](../PeriodRationalTransport.lean) · [Supporting files](../PeriodRationalTransport/)

`SharpPeriods.RationalTransport.verified` concerns two algebraic connections on finite locally free sheaves over the same smooth complex scheme. It compares their local systems of horizontal duals. The linear morphism acts on solution fibers, so its direction is contravariant on underlying bundles.

[Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/periods.md#periodrationaltransport)

</details>

<a name="periodregularsections"></a>

<details>
<summary>Individual algebraic sections of the period bundle · <code>PeriodRegularSections</code></summary>

[Lean source](../PeriodRegularSections.lean) · [Supporting files](../PeriodRegularSections/)

[Theorem.lean](../PeriodRegularSections/Theorem.lean) gives `SharpPeriods.RegularSections.verified`. A choice of cohomology class in each fiber is the image of a global algebraic section exactly when its row coordinates on algebraic charts are holomorphic and are meromorphic at the missing point of every meromorphic arc. The representing section is unique, and can be recovered on every Zariski open.

[PeriodRegularSections/Local](../PeriodRegularSections/Local.lean) · [PeriodRegularSections/Scalar](../PeriodRegularSections/Scalar.lean) · [PeriodRegularSections/Gluing](../PeriodRegularSections/Gluing.lean) · [Full note](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/formal/guides/periods.md#periodregularsections)

</details>
