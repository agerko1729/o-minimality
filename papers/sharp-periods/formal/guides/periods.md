# Scalar periods and quantitative bounds

[Guides by topic](../README.md#guides-by-topic) · [Module index](modules.md) · [Proof of Theorem 1.1](../../../../docs/SharpPeriods.md)

How do you get from an integral to a bound on its graph or on the components of a polynomial zero set? Start with [the language of Theorem 1.1](#periodgeometriclanguage) to see which scalar graphs are admitted. Then use [the presentation theorem](#periodrealized) to find the data and costs needed for an estimate. The theorem chooses one filtration and one exponent function before the cycle and the polynomial test.

The central distinction is between membership in the language and cost in the filtration. For a singular pair, the existence of a comparison with a smooth diagram gives no bound on the size of such a diagram. For the construction of the comparison see [Betti and de Rham cohomology](comparison.md).

## Topics

Choose a topic, then expand a note for the hypotheses, results and Lean files.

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

[Filtration](../PeriodGeometricLanguage/Filtration.lean) compares the resulting definable sets
with the languages using only affine strata, the ordinary cohomological
normalization, intrinsic algebraic sections and explicit projective
periods. Every sharp filtration on one of the equivalent expansions
works unchanged on the others.

[`verified`](../PeriodGeometricLanguage/Theorem.lean) includes the existence and independence
results. Its final field proves the closed [Theorem 1.1](../PeriodTheorem11.lean).

</details>

<a name="periodgeometricscalar"></a>

<details>
<summary>Scalar period graphs · <code>PeriodGeometricScalar</code></summary>

[Lean source](../PeriodGeometricScalar.lean) · [Supporting files](../PeriodGeometricScalar/)

[Graphs](../PeriodGeometricScalar/Graphs.lean) allows one algebraic section on an affine open and one complex output, in two real coordinates. [Domain](../PeriodGeometricScalar/Domain.lean) identifies the semialgebraic domain with the corresponding points of the base. [`GeometricPeriods.From`](../PeriodGeometricPeriods/Branches.lean) requires agreement of scalar **values at endpoints**. On a lower-dimensional domain this can be weaker than agreement of ambient germs. The initial cycle need not return to itself around a loop.

[`verified`](../PeriodGeometricScalar/Theorem.lean) proves that these generators give the same definable sets as arbitrary finite tuples of period values on semialgebraic parameter incidences. Even the scalar graphs of flat cycles on cells suffice. The proof partitions the base into contractible cells, continues a class on each cell and then partitions the incidence over that cell. On each piece the values agree with the pairing against a fixed flat class. Finite unions and coordinate projections recover the original graph.

The arity and degree-one labels in `language` select the generators. To obtain sharp graph costs, [`Common.Restricted`](../PeriodCommon/Restricted.lean) also requires an analytic expression bound. The [example for Proposition 2.3](../../checks/ScopeCheck.lean) supplies both types of evidence.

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

**Geometry and gluing**

The base is a complex scheme locally of finite type.
For a separated finite-type morphism `X → S` and a
closed subscheme `Y → X`, `exists_atlases` covers all
complex points of a quasi-compact base by finitely many
affine opens and constructs the affine intersection
diagrams of their base changes. The base itself need
not be separated. The fibers may be singular or nonreduced.

`Sections` assigns an intrinsic relative Hartshorne–de Rham
class to each such diagram. On a shared affine parameter
patch one can pull back both classes semilinearly and
compare the resulting classes by the canonical change
of cover. `Sections.LocalAgreement` asks for equality there,
on some affine open neighborhood of each common point.
`Patch.overlap` constructs such neighborhoods.
`Sections.gluing` then proves existence and uniqueness
on the covered points of an integration functional on
ordinary relative complex singular homology of the
categorical fiber. No agreement of integrated values
is needed as an additional input. The base coordinates,
the fiber coordinates and the affine covers are all
allowed to differ. `Sections.rechart_value` identifies the
functional after arbitrary changes of the local diagrams.

A `Branch` uses a continuous map of real parameters to the
complex points of the base. It requires quantified
semialgebraic tests for its incidence with the charts
and for the branch labels. The transported classes and
the scalar period have no input tests. `flat` supplies
the continuation hypothesis from a single flat class.
`Initial.continued` permits monodromy of the class when
one initial value per path component continues to a
single-valued scalar and classes lift along the paths.
Transport is agreement in ordinary relative homology
of the family pulled back over the path. In a product
trivialization of pairs this is ordinary parallel transport.
Paths may pass between charts.

**Generators and estimates**

`Generated J` uses only periods of separated finite-type
families with a closed marking, open base charts and
algebraic agreement on their overlaps. For any language
assignment `L`, `period_language J L` says that all these
graphs are first-order definable with real parameters
in `L` exactly when all semialgebraic real integrals and
their absolute convergence loci are definable there.
The converse uses actual smooth affine sphere periods
on one open chart. `same_affine` and `same_projective`
compare the resulting definable sets with the intrinsic
affine-base and smooth projective cyclic-cover languages.

`local_filtration J` gives one sharp filtration and one
component-exponent function for all these graphs, the
affine-base graphs, and every estimate in
`Realized.Conclusion`. In the filtration, the degree is
the sum of the local test budgets. The format is the
maximum of the ambient dimension and the chartwise
formats, including the total dimension of the quantified
incidence on each chart. For unquantified tests it is
at most `K N` where `N` bounds the local presentations
and the ambient dimension. Both `periodFormat` and
`Counts.upper 582` work as `K`. `Branch.Bound` bounds
the number of connected components of the zero set of a
polynomial restriction to the parameterized period. The analytic
estimate `Branch.Price` has polynomial degree in the
sum of test budgets for fixed incidence dimensions.

The estimates also apply to arbitrary regular affine
tests of the base if their functionals agree on the
same fiber. Open charts and algebraic agreement are
sufficient conditions, proved without any bounds on
the comparison maps or on the Betti class.

**Zariski sheaf sections**

`LocalClass.verified` gives the language equivalence and
simultaneous estimates for actual sections of a Mathlib
Zariski sheaf over the base, including sections on opens
that are not quasi-compact.

A representative consists of an affine open of the
base, an intersection diagram of the pulled-back scheme
pair and an intrinsic cohomology class of its completed
relative Čech–de Rham complex. Two elementary identifications
are semilinear restriction to an affine subchart and
canonical change of cover. At a scheme point take the
quotient of the local representatives by the equivalence
generated by those identifications. `LocalClass.sheaf`
is the sheaf of locally represented functions with values
in these germs. `stalk_bijective` identifies the quotient
with the colimit of sections on the point’s open
neighborhoods. `algebraic_restriction` identifies sheaf
restriction with semilinear pullback of representatives.
This construction uses a sheaf of sets. The evaluation
of each germ at a complex point is a complex-linear
functional on relative Betti homology.

`LocalClass.section_of_agreement` upgrades class agreement
on complex points of overlaps to a unique section on the
whole scheme open. Equality of germs persists locally.
Consequently a failure of equality would give a nonempty
locally closed subset with a closed point, since the
base is Jacobson. Conversely, `represented_by` obtains
a finite presentation of every section on a
quasi-compact open. `Covers.eq_values` proves that the
resulting functional is independent of the presentation.
`extends_local` preserves both generator labels when
passing from the original language to the sheaf language.

`Semialgebraic u l` requires a finite family of affine
charts covering the image of a continuous real
parameterization. On each chart, a common finite list
of tests for quantified polynomial sign formulas
determines which parameter-and-coordinate pairs are in
the incidence and which labels they carry. The charts
can be unrelated to the section. `Semialgebraic.any_frame`
transfers the cuts to any other affine chart using
regular rational changes of coordinates. The original
finite cover also gives a quasi-compact open containing
the image within the section's domain.

`LocalClass.any_section` proves first-order definability
of the two-coordinate scalar graph from these parameter
tests, an arbitrary section, and scalar continuation.
For a fixed section, parameter map and cuts,
`LocalClass.any_bound` bounds the scalar graph and the
number of connected components of the projected polynomial
zero locus in parameter space, uniformly in admissible
continuations from Betti classes. When the input and section atlases
differ, these bounds use the **adapted** incidence tests.
No estimate for the cost of adapting unrelated charts is
asserted. With the cuts already on the section charts,
`Bounds.unquantified` and `Bounds.enlarge` retain the
unscaled chart test budgets.

**Transport on a finite subdivision**

`Pathwise.subdivision` proves a finite list of sign tests
for an arbitrary semialgebraic diagram. The tests are
independent of the form, Betti class and homological degree.
Nodewise product homotopies give isomorphisms onto the
homology of the diagram over a path. Comparison with the
diagram over the entire parameter piece then gives
path-independence. Simultaneously trivializing the diagram
arrows is unnecessary.

`Atlas.subdivision` applies this comparison to the
categorical scheme fibers. `finite_transport` gives a
finite affine semialgebraic cover on a quasi-compact base.
`Sections.subdivide` produces a finite sign partition
in the real parameters using their chart incidences.
Transport within a piece is a unique complex-linear
isomorphism that composes along paths.
`Grid.initial_values` constructs flat assignments and
scheme-period branches from arbitrary independently
prescribed initial Betti classes, at most one per sign
piece. `Grid.cost` gives a uniform bound after choosing
the subdivision. `LocalClass.arbitrary_classes` does this directly for
an arbitrary sheaf section with the generator's format
and degree fixed before the classes are chosen. The
result on pieces gives no assertion
of trivial global monodromy across their boundaries.

**Relation to the manuscript**

The graph estimates are for classes in a specified
relative completed algebraic de Rham complex with
compatible local representatives. The format measures
these presentations. It does not estimate their size
from a different description of an abstract flat bundle.
The branch must specify transport and scalar continuation
across the finite pieces.

The [geometric construction](comparison.md#periodrelativebettirealization)
realizes relative Betti cohomology by a regular algebraic
connection on a stable smooth stratum, even for singular
fibers. It gives [quasi-unipotent local monodromy](comparison.md#periodrelativebettimonodromy).
For a separated projection, the [comparison of sections](comparison.md#periodalgebraicbundleactualsections)
maps the sheaf built from affine intersection diagrams to
the regular realizations on strata. Its [kernel](comparison.md#periodalgebraicbundleactualkernel)
consists of sections whose periods vanish in every fiber.
Bijectivity for the completed complex of every singular pair
and Saito's general mixed direct-image construction are
outside these results.

</details>

<a name="periodgeometricproducts"></a>

<details>
<summary>Locally trivial families already generate all period-definable sets · <code>PeriodGeometricProducts</code></summary>

[Lean source](../PeriodGeometricProducts.lean) · [Supporting files](../PeriodGeometricProducts/)

[`GeometricProducts.verified`](../PeriodGeometricProducts/Theorem.lean) proves Theorem 1.1 for two smaller classes of scalar graphs.

* `products` requires a local product of the whole topological pair at each base point. It drops the alternative criterion of homological stability.
* [`selection`](../PeriodGeometricProducts/Families.lean) also requires a smooth affine morphism with affine base and empty marking. The base is smooth of pure dimension. These are absolute periods.

In both cases the underlying differential module is the regular realization constructed from the rational perverse layer. Each structure gives **the same definable sets with real parameters** as the full geometric period structure. Every sharp filtration for one works unchanged for the others. The theorem also applies to any selection of regular realizations containing at least one choice for each pair in the smaller smooth absolute class.

[Partition](../PeriodGeometricProducts/Partition.lean) proves a simultaneous stratification result for any finite list of affine morphisms and closed subfamilies. On each stratum, pullback along a continuous map from a contractible metric space admits a single joint homeomorphism of the entire pair with a product. In particular the pair is locally trivial there. [Reduction](../PeriodGeometricProducts/Reduction.lean) uses this fact to recover the sphere periods from smooth locally trivial families. [Choice](../PeriodGeometricProducts/Choice.lean) proves the two inclusions by algebraic comparison.

For a general nonaffine morphism, the proof of [Betti stability](comparison.md#periodrelativebettigeometric) uses simultaneous products on a finite cover. The single-homeomorphism conclusion in this note assumes that the morphism is affine.

</details>

<a name="periodgeometricresults"></a>

<details>
<summary>Checking the geometric comparison · <code>PeriodGeometricResults</code></summary>

[Lean source](../PeriodGeometricResults.lean) · [Supporting files](../PeriodGeometricResults/)

Start with [Theorem 1.1](../PeriodTheorem11.lean) and the
[mathematical scope of the proof](../../../../docs/SharpPeriods.md#geometric-periods).
The [combined supplement](../PeriodResults.lean) imports the
theorem and all six groups below. Each field of a group is a named
closed proposition, with its proof given in the second part of the
same file.

| Group | What it checks |
| --- | --- |
| [Generators](../PeriodGeometricResults/Generators.lean) | The regular realization of the rational perverse layer, scalar graphs, smooth absolute and mixed period languages, integration and sharp bounds |
| [Comparison](../PeriodGeometricResults/Comparison.lean) | The analytic de Rham complex, strict comparison, rational weight and Hodge structures, algebraization along arcs and the equivalence on a smooth stratum |
| [Betti](../PeriodGeometricResults/Betti.lean) | Relative cohomology, perverse layers, all-degree stratification, base change, exact sequences and geometric monodromy |
| [Bundles](../PeriodGeometricResults/Bundles.lean) | Flat connections, the left differential action, intrinsic relative forms, smooth diagrams and integration |
| [Arithmetic](../PeriodGeometricResults/Arithmetic.lean) | Curve tests, global nilpotence, algebraization, regularity and monodromy |
| [Specializations](../PeriodGeometricResults/Specializations.lean) | Filtrations for specialization, monodromy and comparison with nearby cycles along transverse equations |

The final lines of the [target list](../targets.txt) specify both
the proof names and the expected proposition names. Bundling
the smaller statements lets one export contain all their proof
bodies within the Windows command-line limit. The list also names
Theorem 1.1 and the main comparisons individually.

The [audit](../../../../scripts/AuditAdditions.lean) checks the
import graph and dependencies of **every** declaration, including
helpers outside the targets. The [verification record](../../../../docs/SharpPeriods.md#verification)
gives the separate kernel checks and export digest.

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
   The sharp cost is $(A,D)$. Here $A$ may be the manuscript’s
   $K(N)$ or $L_0^{\circ 630}(2^{20}+N)$.

The proof also works for a larger period language if it contains
the explicit [projective graphs](../PeriodCyclic.lean) and its
generators are definable in the analytic structure. Both requirements
are ordinary first-order inclusions. No bound on the cost of other
generators is required. [The construction](../PeriodCommon/Restricted.lean)
retains the admitted prices on all first-order definable sets of
the chosen language before passing to sharp cell decomposition.

For the unrestricted geometric Gauss–Manin language, one must
justify these inclusions for algebraic families that have no
diagram in the input. The theorem for the specified generators
has no such premise.

</details>

<a name="periodintrinsic"></a>

<details>
<summary>Absolute and relative periods in local coordinates · <code>PeriodIntrinsic</code></summary>

[Lean source](../PeriodIntrinsic.lean) · [Supporting files](../PeriodIntrinsic/)

[`SharpPeriods.Intrinsic.branches_verified`](../PeriodIntrinsic/Branches.lean) gives the
unquantified graph and polynomial zero bounds with the manuscript’s
$K(N)$. [`input_verified`](../PeriodIntrinsic/Input.lean) also admits quantified cuts
and the smaller bound $L_0^{\circ 542}(2^{20}+N)$.
[PeriodRealized](../PeriodRealized.lean) places these and the
[finite diagram bounds](../PeriodDiagramAtlas.lean) in one filtration.

* [Syntax.lean](../PeriodIntrinsic/Syntax.lean) permits separate polynomial graph
  descriptions or quotients for the coordinate map and form
  coefficients. [Evaluation.lean](../PeriodIntrinsic/Evaluation.lean) identifies the
  resulting form on a test frame with the indexed sum of wedges.
* The [data on a fiber](../PeriodIntrinsic/Family.lean) use relatively open charts
  with local smooth extensions, agreement along analytic germs and
  the absolute or relative differential identities. At degree zero
  the restriction to the boundary must vanish. These conditions and
  closedness of the boundary are needed only at the slots used.
* [Represent.lean](../PeriodIntrinsic/Represent.lean) glues ambient forms by a partition
  of unity. [Independence.lean](../PeriodIntrinsic/Independence.lean) proves that every
  such representative gives the same functional on ordinary singular
  homology with complex coefficients.
* The partition of unity is never charged as a semialgebraic map.
  [Selection.lean](../PeriodIntrinsic/Selection.lean) chooses an active chart.
  [Pullback.lean](../PeriodIntrinsic/Pullback.lean) and [Density.lean](../PeriodIntrinsic/Density.lean)
  recover the simplex integrand from that chart almost everywhere.
  [Comparison.lean](../PeriodIntrinsic/Comparison.lean) gives bounded tables of
  integrals over a simultaneous triangulation of the pair.
* [Local.lean](../PeriodIntrinsic/Local.lean) assembles the graph using either a flat
  class or path-independent evaluation after transport. Constants
  may be chosen separately across the branch cuts. The bound is
  independent of the transported class.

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

**Geometric statements**

The [entry module](../PeriodDomains.lean) imports two closed theorems.
All names in this note are relative to `SharpPeriods`.

| Theorem | Input | Conclusion |
| --- | --- | --- |
| [`Boxes.zero_periods_verified`](../PeriodDomains/ZeroTheorem.lean) | Semialgebraic graph of a fiber and a closed zero-form, coefficient relation, branch cuts, scalar period given by transported point sums | `Boxes.ZeroClaims` gives the analytic graph bound, a sharp filtration in the expansion by these graphs, sharp cell decomposition and polynomial bounds on the connected components of polynomial zero sets. |
| [`Relative.exact_periods_verified`](../PeriodDomains/Relative.lean) | Exact one-form with a primitive, relative correction and a finite real chain of smooth arcs whose boundary class is transported | `Relative.ExactClaims` gives integrability and the same graph and zero bounds. One sharp filtration retains both types of period costs. |

Write $b$ for the number of real parameters, $a$ for the number of
slots, and $r$ for the maximum number of auxiliary real variables
used in a domain formula. For template size $N$ and sign budget $D$
the analytic graph costs are bounded by

$$F_\Psi=K(N),\qquad D_\Psi=(K(N)+3)(D+K(N)+2)^{1000^{b+a+r+2}}.$$

The cost in the sharp filtration is $(\max(K(N),b+a+r),D)$.
At $r=0$ the format is $K(N)$. The effective exponent is monotone
and primitive recursive. The polynomial zero bound also holds in
parameter dimension greater than one.

*Zero-forms*

[`ZeroPeriod`](../PeriodDomains/ZeroTheorem.lean) includes the actual fiber and form.
The [syntax bound](../PeriodDomains/Syntax.lean) counts the distinct tests in their
joint graph, the nodes of each polynomial tree, and the largest exponent.
It allows arbitrary real constants. The [integer estimate](../PeriodDomains/Majorant.lean)
bounds the resulting format by four iterations of $L_0$ at $2^{20}+N$,
hence by the paper's $K(N)$.

The integral over a zero-cycle is the sum of the form values at its
points with their coefficients. [`PointCycles`](../PeriodDomains/ZeroForms.lean) allows
an unbounded number of points, with arbitrary matrix coefficients
on real value coordinates. On any admissible path, continuous lifts
give the specified scalar at the endpoint. The points themselves
can have monodromy. [`ZeroPeriod.of_covering`](../PeriodDomains/ZeroTheorem.lean)
derives this hypothesis for finite covering families from
[scalar independence from an initial cycle](../PeriodDomains/PointTransport.lean).
Finite fibers need no differential condition.

For positive-dimensional fibers,
[`closed_zero_form`](../PeriodDomains/Closed.lean) proves local constancy from vanishing
of the derivative within the fiber. A [slice of a cylindrical cell](../PeriodDomains/Fibers.lean)
is connected, so each fiber has only finitely many form values.
Their [continuous sections](../PeriodDomains/Sheets.lean) have disjoint graphs over
the slots being used. Continuous transport stays on one section.
[Collecting coefficients](../PeriodDomains/Linear.lean) associated with the same section
gives a bound independent of the original chain length.

*Exact relative one-forms*

[`OneChain.integral_exact`](../PeriodDomains/ExactIntegral.lean) identifies
$\int_\gamma df-\int_{\partial\gamma}\eta$ with the zero-form
pairing of $f-\eta$ on the formal boundary. It uses Mathlib's
curve integral and proves integrability on each arc. The differential
of $\eta$ on the relative subspace $Z$ must agree with the restriction
of the one-form. By [`closed_relative_form`](../PeriodDomains/Closed.lean), $f-\eta$
is locally constant there. Pairing is invariant under addition of
boundaries of continuous paths in $Z$.

[`ExactPeriod`](../PeriodDomains/Relative.lean) charges the semialgebraic graph of
$(f-\eta)|_Z$ in the template. The primitive and this graph description
are supplied. Boundary transport allows changes of representative by
a boundary in $Z$. No degree bound on the paths and no upper bound on
the number of arcs are needed. The theorem gives no procedure to find
a primitive for a general one-form.

**Domain restrictions and transported classes**

[Sign formulas](../PeriodDomains/Formulas.lean) use the next auxiliary real coordinate
for each quantifier. All polynomials are renamed into one common
ambient list before [charging distinct tests](../PeriodDomains/Signs.lean).
Quantifiers can alternate and formulas can have different depths.
[Quantifier elimination](../PeriodDomains/Elimination.lean) produces actual syntax for
a quantifier-free formula, counting every test occurrence in it.

[`quantified_decomposition`](../PeriodDomains/Decomposition.lean) constructs a common
cylindrical partition before the formulas are selected. The cell count
and the sum of the description costs, including repetitions across all
levels, satisfy the bound in [§5.1](../../paper.tex).
The [continuous root walls](../PeriodDomains/Roots.lean) produce [recursive cells](../PeriodDomains/Shapes.lean)
with local regular polynomial equations. [Vertical projection](../PeriodDomains/Contraction.lean)
is a homotopy equivalence, so each cell is contractible.

[`quantified_assembly`](../PeriodDomains/Assembly.lean) and [`branch_cost`](../PeriodDomains/Branches.lean)
give the [§4.7](../../paper.tex) expression bound. Only cells at
level $b+a$ enter the expression, so the analytic format is independent
of $r$. [`transported_cost`](../PeriodDomains/Transport.lean) uses composition of transport,
scalar independence from an initial class, and bounded tables of basis
evaluations with coordinates constant in each slot trivialization.
[The union and zero estimates](../PeriodDomains/Consequences.lean) give the bounds for
several templates and intersections with polynomial hypersurfaces.

The [integration theorem](../PeriodIntegration.lean) and
[diagram estimates](../PeriodRealized/Estimates.lean) give bounds
in higher degrees for the indicated presentations. There is no
size estimate for producing such a diagram from equations of a
singular pair. The zero-form and exact relative results above
require no separate cost estimates for basis evaluations.

</details>

<a name="periodslots"></a>

<details>
<summary>Coefficients and rational parameter maps · <code>PeriodSlots</code></summary>

[Lean source](../PeriodSlots.lean) · [Supporting files](../PeriodSlots/)

[`Slots.verified`](../PeriodSlots/Claims.lean) counts real coefficient slots,
checks polynomial expansion in the real expression syntax and
bounds substitution by rational functions of the parameters.

For $L$ polynomials of degree at most $d$ in $h$ variables, the
dense array has $L\binom{h+d}{h}$ real slots. Complex coefficients
use twice as many. [Recovery](../PeriodSlots/Complex.lean) is exact, including
zero coefficients. [Expansion](../PeriodSlots/Template.lean) bounds the written
size by $16(s+b+h+a+d+k+2)^4$, with the index costs included.

[Substitution](../PeriodSlots/Substitution.lean) tracks the original domain tests,
nonvanishing denominators and the graph equations. For $a$ slots,
domain budget $D_U$ and map degree $d_t$ one may use
$D=1+D_U+2a(d_t+2)$. The format can be fixed independently of
$d_t$. [The prices](../PeriodSlots/Applications.lean) hold simultaneously for
the three period presentations and for absolutely convergent
parameter integrals.

</details>

<a name="periodcounts"></a>

<details>
<summary>Quantitative period bounds · <code>PeriodCounts</code></summary>

[Lean source](../PeriodCounts.lean) · [Supporting files](../PeriodCounts/)

The bound `SharpPeriods.Counts.upper k N` is
`levelZero^[k] (2^20 + N)`. Import `PeriodCounts` for the closed
specification `SharpPeriods.Counts.verified : Claims`.

- `Scales` bounds the raw packing cost, selector, coefficient norms,
  sector presentations, both costs of the horizontal family, and
  the sign tests for the admissible volume domain.
- `Integral` bounds graphs of the weighted volume and parameter
  integrals, including the locus of absolute convergence. If the
  numerical lift and the fixed dimensions and degrees fit in
  `upper k N`, the volume on the dense locus costs at most
  `upper (k+104) N`, the full admissible locus costs at most
  `upper (k+106) N`, and semialgebraic integration costs at most
  `upper (k+133) N`.
- `Configuration` proves the existence of the algebraic labels
  and local models with the required differential laws and a
  uniform discrete size bound of `upper 100 N`. The height
  estimate on the ordinary system uses 17 iterations, the
  projective alteration 53 and the logarithmic model 30.

`scale_integral` and `scale_period` use `ScaleBound k` to
replace an unspecified common analytic scale by a bounded one,
allowing a different choice of labels.
[`Witness.scale_verified`](../PeriodWitness/Theorem.lean) proves
`ScaleBound 119`. Substituting $k=119$ gives the
[weighted volume and parameter integral bounds](#periodvolumes-numerical-bound-in-arbitrary-dimension).

</details>

## Integrals and weighted volumes

The [volume reduction](#periodvolumes) treats the absolute convergence locus and the graph on that locus. Follow the [transport of moments](#periodtransport) for the equations used in the estimate. The reverse inclusion of definable sets uses special period families.

<a name="periodgeometricintegrals"></a>

<details>
<summary>Geometric periods and parameter integrals · <code>PeriodGeometricIntegrals</code></summary>

[Lean source](../PeriodGeometricIntegrals.lean) · [Supporting files](../PeriodGeometricIntegrals/)

The closed certificate is `SharpPeriods.GeometricIntegrals.verified`.

* `decompose` partitions the affine open supporting an algebraic section. Over each piece, the graph of its single-valued scalar period is exactly the projected graph of a finite diagram of completed algebraic forms with an ordinary Betti pairing.
* `compare` transfers the section to a relative de Rham class and realizes all its periods in one diagram on the model chart. `computes` identifies the two integrals on tame chains, and `representative` supplies such chains for all total homology classes.
* `minimal` proves that an expansion admits geometric scalar periods if and only if it admits the convergence loci and values of absolutely convergent semialgebraic parameter integrals. `intrinsic` and `projective` give equality of definable sets with the intrinsic scheme and projective period languages.

The size of an individual diagram is finite. The decomposition gives no numerical bound in terms of the input family for a general regular realization. The explicit bounds in Theorem 1.1 are for the specified presentations and integrals.

</details>

<a name="periodvolumes"></a>

<details>
<summary>Semialgebraic integrals · <code>PeriodVolumes</code></summary>

[Lean source](../PeriodVolumes.lean) · [Supporting files](../PeriodVolumes/)

Import `PeriodVolumes`. The declarations in this module belong to
`SharpPeriods.Volumes`.

**Reduction to a single weighted family**

[`volume_reduction_verified`](../PeriodVolumes/Rates.lean) converts a monotone
primitive recursive bound for weighted volumes into one for the
absolute convergence locus and the graph of the Lebesgue integral there.
The [numerical bound](#periodvolumes-numerical-bound-in-arbitrary-dimension) below
supplies the required estimate. `WeightedEstimate.quantified` gives separate bounds for format
and degree. It takes one weighted estimate and a real sign formula for the
partial graph of the integrand. Quantifiers may alternate, and the formula
may be arbitrarily long for a fixed list of tests.

The weighted family has labels $P_0,\ldots,P_\ell,Q$ in independent copies
of the same full coefficient space. On the closed ball of radius two,
$Q\gt \prod_i P_i$, and on its boundary $P_0\lt 0$. The integral is over the open
ball where every lower label is positive. Its integrand is
$\sqrt{\prod_iP_i/Q}$. It suffices to bound this graph on the
admissible part of **one dense set** of coefficients. In particular,
`generic_dense` allows the complement of a nonzero polynomial's zero set.
`region_budget` gives the sign bound after imposing admissibility.

For the volume approximation in §§4.1–4.3 of the [paper](../../paper.pdf),
Lean lets the ball label vary along with the others. At the limit it
is $1-\sum_j x_j^2$. Lower labels
approach their targets strictly from below on the closed ball. This gives
pointwise convergence even at parameters where a polynomial is identically
zero. The Boolean decomposition treats equality by subtraction and handles
the same exceptional parameters. Neither step discards a parameter set of
measure zero.

- `Subgraphs`, `Measure`, `Improper`, `Signed` prove the signed subgraph
  identity and the criterion for absolute convergence by exhaustion.
- `Boolean`, `Signs`, `Strict`, `Parts`, `Reduction` pass from a quantified
  input formula to bounded strict sign regions.
- `Weighted`, `Arrangement`, `Coordinates`, `Generic`, `Region`, `Limits`,
  `Approach`, `Substitute`, `Universal` prove convergence in coefficient
  space and bound the cost of specialization.
- `Rates` gives the uniform primitive-recursive transformation.

</details>

<a name="periodvolumes-numerical-bound-in-arbitrary-dimension"></a>

<details>
<summary>Numerical bound in arbitrary dimension · <code>PeriodVolumes</code></summary>

[Lean source](../PeriodVolumes.lean) · [Supporting files](../PeriodVolumes/)

[`Bridge.volumes_verified` and `Bridge.integrals_verified`](../PeriodIntegral.lean)
prove uniform bounds using [flat equations for the moments](../../../../docs/SharpPeriods.md#flat-equations-for-weighted-volumes)
on a dense open set and [extension by continuity](../PeriodBridge/Closure.lean).

[`Witness.verified`](../PeriodWitness/Theorem.lean) gives explicit bounds
on both format and degree in the analytic filtration $\Psi$. Write
$U_j(N)=L_0^{\circ j}(2^{20}+N)$, with $L_0(t)=2^{(t+1)^4}$.

- `Witness.weighted_verified` proves [`WeightedBound`](../PeriodVolumes/Rates.lean)
  with $U_{223}$. This supplies the premise of `ReductionClaims`.
- For fiber dimension $m\gt 0$, degree cap $d\gt 0$ and $m+d+\ell\le N$,
  $U_{225}(N)$ bounds the weighted graph on the full admissible locus.
- `Witness.integrals_verified` gives $U_{252}(N)$ for the absolute
  convergence locus and the integral graph. Here $N$ bounds the number
  of simultaneous real variables, the number of distinct sign tests
  and their degrees. The coefficients may be arbitrary real numbers.

For separate degree bounds in the sharp filtration, see
[`Templates.tree_verified`](../PeriodTemplates/Tree.lean) and the
[proof guide](../../../../docs/SharpPeriods.md#the-explicit-bound).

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

For $k$ parameters, at most $M$ components per fiber, a sign formula
using $N$ coordinates, test budget $H$ and polynomial degree $d$, the
sharp format is $\max(2k+2M+5,N)$ and the degree is $\max(1,H,d)$.
The automatic bound on $M$ depends only on $N,H$. In particular, increasing
the degree of the integrand does not change the format. The intermediate
`Line.polynomial_cost` works for any family with a bound in the analytic
filtration and a uniform component count.

`Tiling` describes a bounded fiber up to its finitely many endpoints.
`Primitive` integrates a multivariate polynomial in its last variable.
`Tails` proves that on unbounded fibers the only integrable polynomial
is the zero polynomial in that variable. `LineCosts`, `Line` and
`LineTheorem` quantify over endpoints and retain the original degree
charges in the sharp filtration.

</details>

<a name="periodtransport"></a>

<details>
<summary>Transport of real polynomial moments · <code>PeriodTransport</code></summary>

[Lean source](../PeriodTransport.lean) · [Supporting files](../PeriodTransport/)

The results address the integral differentiation and vertical relations used in
§§4.2 and 4.4, by direct integration on the radius-two ball. Import
`PeriodTransport` and open `SharpPeriods.Transport`.

**What is proved**

* `verified : Claims` gives integrability, linearity in the numerator,
  Fréchet differentiability in all label coefficients, the connection
  formula for any polynomial lift of a direction, and the vanishing of
  vertical relations.
* `volume_verified : VolumeClaims` identifies the actual weighted volume
  with a polynomial moment and differentiates its moving numerator.
* `varying_derivative` allows any jointly C¹ numerator. `period_derivative`
  works on arbitrary compact spatial regions with explicit uniform bounds.

The polynomial hypotheses are an open parameter set with `PolyUnits` and
a negative label at each point on the spatial sphere. A unit lift translates
one label by a constant. Its coefficients must vary continuously through
some bounded degree. The formula at a parameter holds for **every** lift
of the chosen direction there. The volume theorem also uses the strict
roof inequality in `Volumes.admissible`.

**Why crossings are integrable**

`Factor` and `Density` replace each positive inverse square root by
$t\sqrt t/(t^2+\varepsilon)$. The logarithmic slope lies between
$-1/2$ and $3/2$. The resulting products vanish locally at the boundary.
`Divergence` and `Lift` give integration by parts on the fixed compact
set and the differential identity for the products.

In `Mass`, multiplying a unit field by its label makes it vertical.
The divergence identity bounds the integral by a constant times the
integral with that extra label inserted. Inserting every label gives
a continuous majorant, and Fatou's lemma gives integrability of the
limiting density.

`Deficit` repeats the estimate with the eighth root of
$\varepsilon/(t^2+\varepsilon)$ on one label. Its additional logarithmic
slope is at least $-1/4$. Summing these estimates bounds the missing mass
by a constant times $\varepsilon^{1/8}$. In `Vertical` and `Approximation`
the same deficit controls the error in each differentiated integral.
`Derivative` and `Local` thus obtain locally uniform convergence of
the derivatives in operator norm. `Polynomial`, `Moments`, and `Volume`
specialize these results to the coefficient space and the strict region.

The [finite system and flat reduction](../../../../docs/SharpPeriods.md#flat-equations-for-weighted-volumes)
supply the polynomial lifts on a dense open set and bound the number
of moments. Regularity at singular parameters is a separate question.

</details>

<a name="periodconverse"></a>

<details>
<summary>Converse inclusion of the period reduct · <code>PeriodConverse</code></summary>

[Lean source](../PeriodConverse.lean) · [Supporting files](../PeriodConverse/)

`SharpPeriods.Converse.verified : Claims` identifies the first-order
sets definable with real parameters by naming all semialgebraic integral
templates with those definable by naming the regularized simplex
moments of `Primitive`. Any expansion naming these moments also defines
the transported graphs of `Cycles.Geometric` and
`Triangulating.Embedded` periods.

**Reduction**

- `Primitive` uses the regularization `x / sqrt(δ²+x²)`, for `δ > 0`.
  An auxiliary factor tends to one in the interior of the simplex.
- `Signs` expresses arbitrary Boolean conditions as polynomials in
  limiting signs. This works when a test vanishes identically on a
  fiber. Dominated convergence recovers the exact volume.
- `Logic` and `Integrals` pass to arbitrary bounded regions by affine
  substitution, then to improper volumes, signed integrals and the
  locus of absolute convergence. The integral theorem permits zero
  integration variables and quantified input.
- `Branches` gives partial graph extensions for simplex moments and
  finite complex linear combinations. The slot set on which the
  extension agrees need not itself be definable. Assembly uses path
  components inside a finite cylindrical decomposition.
- `Reduct` passes from named graphs to first-order definable sets. It
  also permits transferring a sharp filtration to a language of the
  same strength whose atoms already have the specified costs.
- `Equivalent` proves that the moment kernels are semialgebraic and
  integrable. `Language` includes coefficient substitutions and
  recovers unsubstituted integral graphs by diagonal substitution.

The language comparison is qualitative. The numeric labels of
`Moments` serve only to select the named relations. The cost of a
period presentation and the realization of these moments by algebraic
cycles are separate results.

</details>

<a name="periodsphere"></a>

<details>
<summary>Smooth affine periods and semialgebraic integrals · <code>PeriodSphere</code></summary>

[Lean source](../PeriodSphere.lean) · [Supporting files](../PeriodSphere/)

Import `PeriodSphere`. The principal result is `SharpPeriods.Sphere.verified`.

**Which periods suffice?**

Take arbitrary complex polynomials $D_j(s,y)$ and $H(s,y,z)$.
Use the affine family

$$\sum_{i=0}^n y_i^2=1, \qquad z_j^2 D_j(s,y)=1$$

and its regular relative form
$`H\,d(y_1^2)\wedge\cdots\wedge d(y_n^2)`$.
Restrict the parameters to the open complex set where each
$D_j$ has strictly positive real part everywhere on the real sphere.
On the real sphere take the unique lifts with $\Re z_j\gt 0$.

`period_language` proves that an expansion of the real field
defines all these complex scalar period graphs if and only if it
defines the absolute convergence loci and partial integral graphs of
all semialgebraic real-valued families. The comparison uses real
parameters. `quantified` permits a quantified sign formula for the
integrand graph. `same_sets`, `same_embedded`, `same_differential`
and `geometric_language` compare the resulting structure with the
integral templates and the period structures specified in the other
trees. No estimate on zeros or hypothesis on the cost of a period
enters these comparisons.

**Algebra, cycles and integration**

* `Equations` through `Points` construct the coordinate ring,
  prove `Algebra.Smooth` over the parameter polynomial ring, and
  prove `Algebra.Etale` and `Module.Finite` over the principal open
  subset of the relative quadric. `System.complex_points` identifies
  ring maps over a prescribed complex parameter with the solutions
  above. `System.eval_asElement` evaluates polynomial regular
  functions at these points. `System.fiber_count` gives exactly
  $2^q$ sheets for $q$ nonvanishing denominators.
* `Chart`, `Cycle` and `Lift` construct the signed sum of the
  $2^{n+1}$ orthant maps from the standard simplex. Each face
  cancels with its reflection. `integer_weights` supplies the signs
  as integers. `Lift.transport` uses the induced map of ordinary
  singular homology over the path, and `System.travels_iff` gives
  uniqueness on product strata supplied by `System.subdivision`.
* `Exterior` and `Level` prove that on a regular complex level set
  a holomorphic coordinate wedge of top degree is closed under
  Mathlib's real exterior derivative. `Rank` computes the vertical
  complex Jacobian and the unique tangent lift.
* `System.unique_pairing` descends integration to ordinary
  singular homology with complex coefficients by semialgebraic
  Stokes. `System.period_eq` computes that pairing by Bochner
  integrals over the standard simplex. `System.period_holomorphic`
  differentiates under these integrals.
* `Regularized.evaluates` constructs a polynomial system for each
  regularized sign moment in [`PeriodConverse`](#periodconverse). Every orthant
  contributes the same amount after multiplication by its
  orientation sign. The weight divides by the number of orthants.

The first-order equivalence does not supply a numerical bound for
the complexity of the inverse reduction. `same_filtration` transfers
a given sharp filtration of the differential periods to the sphere
expansion with identical costs.

</details>

<a name="periodaffinesphere"></a>

<details>
<summary>Scheme periods and semialgebraic integration · <code>PeriodAffineSphere</code></summary>

[Lean source](../PeriodAffineSphere.lean) · [Supporting files](../PeriodAffineSphere/)

`SharpPeriods.AlgSphere.verified` collects the realization of
smooth affine sphere periods and the converse for the intrinsic
periods on closed scheme pairs from [`PeriodSchemePeriods`](#periodschemeperiods).

For any real language assignment `L`, `period_language J L`
identifies two conditions.

* Every graph in `Schemes.Generated J` is first-order definable
  with real parameters in `L`.
* Every real semialgebraic integral, together with its absolute
  convergence locus, is definable in `L`.

`same_sets` and `same_projective` compare the definable sets
with those of the integral language and the smooth projective
cyclic-cover language. `scheme_filtration J` proves
`FullConclusion (Schemes.Generated J)`, including every
estimate of `Realized.Conclusion`. In that very filtration a
scheme-period graph of template size `N`, branch degree `D`
and total incidence dimension `b+a+r` has degree `D` and
format `max (K N) (b+a+r)`. Both `periodFormat` and
`Counts.upper 582` work for `K`. With no extra quantified
variables the maximum is `K N`. The polynomial zero-set
component bound uses the same exponent function across all
generators. The first-order equivalences do not require a
computable choice of generator labels.

**The converse**

Take the relative complex quadric `Σ yᵢ² = 1` over a polynomial
parameter ring. On the open locus where all the polynomial
denominators `Dⱼ` are nonzero adjoin inverse square roots
`zⱼ² Dⱼ = 1`. `smooth_family` gives smoothness of the actual
morphism of schemes. The marked scheme is empty. On the open
complex parameter set where each denominator has positive real
part everywhere on the compact real sphere, the orthants lift
continuously, using the roots with positive real part.

The regular algebraic form is the polynomial weight times the
wedge of `d(yᵢ²)` for the coordinates after the first. To prove
closedness in the Kähler complex, `initial` uses the quadric
relation at a different slot, so the proof works on the equator
without inverting a coordinate. The inverse-square-root relation
then eliminates the differential of each new generator.

`Single.identify` applies to an arbitrary closed subscheme
of a smooth affine scheme. It identifies the ambient completed
Čech–de Rham cohomology with the intrinsic cohomology of the
actual affine scheme diagram. `Single.pairing` preserves the
corresponding ordinary integration functionals.

`betti_period` evaluates the intrinsic class at an explicit
ordinary singular homology class of the categorical fiber.
The chart calculation uses the almost-everywhere analytic
germs of the tame singular simplices. At interior points the
differentials of the squared coordinates give the identity
matrix. The derivative can be unbounded at the faces. The
orthant boundaries cancel with integral orientation signs.
`betti_travels` proves endpoint agreement on pullbacks along
all paths in the branch. `Single.models` gives finite Hardt
trivializations of affine pairs, and `travels_iff` identifies
the unique transported class in any such product.
`presentation` and `graph_eq` give exactly the two real
coordinates of the holomorphic complex period. This permits
application of the volume converse in [`PeriodSphere`](#periodsphere).

**Interpretation**

The theorem is for intrinsic relative Hartshorne–de Rham
classes on finite affine intersection diagrams and actual
singular homology. It does not construct Saito's smooth mixed
Hodge module on a stratum, identify arbitrary algebraic sections
of its underlying flat bundle with these classes, or prove
regular singularity and quasi-unipotence for arbitrary families.
Equality of the resulting first-order definable sets with the
projective language does not give those comparison theorems.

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

Import `PeriodCyclic`. The closed target
`SharpPeriods.Cyclic.verified : Claims` combines a geometric certificate
for each generator with the first-order language comparison.
`same_sets` identifies the definable sets of `Generated K` with those
of `Templates.Integrals H`, for all price functions. In particular the
conclusion includes absolute convergence loci and arbitrary restrictions
admitted by the integral templates. The comparison uses real parameters.
`complex_verified : ComplexClaims` gives the same result with both
real coordinates of the complex periods.

**Generators**

Let `A` and `B` be homogeneous polynomials of degrees
`M = 2d + 3(n+1)` and `d`, with polynomial dependence on the slots.
The complex projective hypersurface has equation
`Z^(2M) = A(Y₀², …, Yₙ²)`. The base is the principal open on which
the determinant in `Fermat` is nonzero. The period uses real slots
where `A` is positive on the standard barycentric simplex.

- `Algebraic` proves properness over compact sets, the fiberwise
  Jacobian criterion in every chart, and regularity of the relative
  differential form by explicit polynomial quotients. `Projective`
  realizes points by Hermitian projectors and proves equality precisely
  up to a nonzero scalar.
- `Residue` proves invariance under changing the homogeneous lift
  and under adding radial components to tangent vectors. The form on
  a lift is `2^n B(Y²) ∏ Yᵢ² det[Y, dY] / Z^M`. Euler's identity
  gives its regular extension, including at `Z = 0`.
- `Form`, `Closed` and `Description` give a smooth, semialgebraic
  ambient representative. Its restriction agrees with the algebraic
  form. Its exterior derivative vanishes on fiber germs.
- `Sphere`, `Integral` and `Pairing` lift the signed sphere cycle
  through the positive root. They prove transport along every path in
  the parameter domain and compute the period in absolute singular
  homology. Its value is `2^(n+1)` times the simplex integral of
  `B(u) ∏ √uᵢ / √A(u)`.

**Converse**

`Deform` perturbs a positive denominator toward a Fermat polynomial.
The determinant is nonzero on a punctured interval in each parameter
fiber and the integrals converge as the perturbation tends to zero.
`Language` recovers all regularized sign moments by homogenization
and polynomial arithmetic. [`PeriodConverse`](#periodconverse) supplies the limit and
exhaustion arguments for general semialgebraic integrals.

`Generators` records these periods in `Stokes.Given`.
`period_language` and `between` give the comparison for arbitrary
expansions and intermediate period classes. The cost of a generator
is a finite witness for the semialgebraic presentation. No effective
cost in the reverse direction is asserted. The geometry uses equations,
Jacobian surjectivity and overlapping differential forms in projective
coordinates. It does not require a general scheme-theoretic theory
of smooth morphisms or a de Rham comparison axiom.

</details>

## Chains, forms and finite diagrams

To apply a graph estimate, follow the passage from a singular class to [triangulated cycles](#periodcycles), then to integrals of forms. A [charted diagram](#perioddiagramatlas) includes its maps and cocycle in the input.

<a name="periodcycles"></a>

<details>
<summary>Triangulated relative periods · <code>PeriodCycles</code></summary>

[Lean source](../PeriodCycles.lean) · [Supporting files](../PeriodCycles/)

This package connects §4.5 of the period paper with Mathlib's relative
singular homology of topological pairs over ℂ and Bochner integration.
Import `PeriodCycles`. Names below are in `SharpPeriods.Cycles`.

**Main results**

| Checked proposition | Scope |
| --- | --- |
| `Chains.comparison_verified : Chains.ComparisonClaims` | Every relative singular class of a finite geometric simplicial pair has a simplicial representative. A simplicial chain vanishes in the quotient by relative singular boundaries exactly when it has a simplicial filling modulo the relative subcomplex. |
| `cycle_reduction_verified : ReductionClaims` | A comparison with finitely many semialgebraic simplex moments and a uniform weighted-integral estimate imply a sharp cost for all scalar continuations. |
| `triangulated_verified : TriangulatedClaims` | Constructs the finite comparison from a compatible triangulation and an integration pairing. Given a weighted estimate, it suffices to count the vertices, dimensions, and tests on the realization and form coefficients. |
| `Polynomial.polynomial_cycles_verified : Polynomial.Claims` | Unconditional estimate for a supplied comparison with polynomial dependence on the slots. The number of terms is unrestricted. |
| `Polynomial.triangulated_verified : Polynomial.TriangulatedClaims` | Unconditional estimate for a compatible triangulated integration pairing with polynomial dependence. There is no charge for the number of vertices or the semialgebraic complexity inside a simplex. |

The common `Conclusion` includes a primitive-recursive monotone format
`K`, an explicit cost in the original ambient filtration, a sharp
filtration retaining the degree of the cut formulas, and polynomial
bounds on the components of polynomial zero sets. For an unquantified
cut the charge in the sharp filtration is exactly `(K N, D)`.
With `r` auxiliary real variables, the format also dominates the
total number of cut variables. The scalar may be recorded through
one or two real-linear output coordinates.

**Geometry and analysis**

* `analytic_ae` proves local analyticity almost everywhere on the
  source of a single-valued semialgebraic graph. `density_integrable`
  bounds each Jacobian minor by change of variables after a
  connected-fiber decomposition. It applies to continuous compact
  semialgebraic simplex maps with unbounded derivatives.
* `Chains.integrate` evaluates a Mathlib continuous alternating
  form on a singular simplex. It uses the independent barycentric
  coordinates and the actual Lebesgue integral of the pullback.
  `simplex_congr` proves independence of the extension off the
  simplex. `simplexIntegral_zero` gives ordinary evaluation in
  dimension zero.
* `Chains.encode_boundary` identifies the alternating face
  differential in free coordinates with Mathlib's differential.
  `Chains.finite_kernel` uses iterated barycentric subdivision,
  carrier-preserving vertex approximation and a simplicial
  correction homotopy. Degenerate and differently ordered
  vertex simplices are allowed.
* `Transport.Flags.coreMap_iso` applies to unions of relatively
  open faces when the relative part is closed in the total part.
  The retraction keeps the vertices of the barycentric subdivision
  corresponding to included faces, then renormalizes their weights.
* `Transport.Product.unique_transport` proves uniqueness of
  transport over a product with jointly continuous forward and
  inverse maps. `Pairing.flat_continuation` and
  `Pairing.Initial.continuation` allow flat sections and
  path-independent scalar continuation from an initial class.
  The latter does not require path-independent continuation of
  the class. `Comparison.constant_chain` extracts one vector of
  complex coefficients on each cut piece.
* `Chains.Stokes.descend` and `Triangulation.of_stokes` construct
  the unique fiber pairing from finite cochain identities.
  `Triangulation.Realization.evaluates_of_fiber` goes in the
  other direction. A given pairing agreeing with the integrals
  on semialgebraic singular representatives computes the
  triangulated moments.
* In the polynomial case, interpolation on the slot set gives
  degree at most `n*d+e` for an `n`-simplex whose map and
  evaluated form coefficients have respective degrees `d`
  and `e`. Neither a polynomial extension in the simplex
  variables nor a regularity bound on their derivatives is
  needed.

**Inputs for the general period theorem**

| Input | Where it is used |
| --- | --- |
| A product of pairs on each slot piece, compatible open faces, and a semialgebraic realization | `Triangulation` and `Triangulation.Realization` specify the geometry. |
| An integration pairing on the relative groups | `Chains.Evaluates` states agreement with actual integrals on semialgebraic cycles. Finite Stokes identities suffice for constructing a pairing in one chart. Compatibility across charts still requires geometric identities or a given global pairing. |
| A flat section or path-independent scalar germ with lifts | `Pairing.Continuation` records the continuation used in assembly. |
| A uniform estimate for the strict weighted volume family | [`Witness.weighted_verified`](../PeriodWitness/Theorem.lean) supplies `Volumes.WeightedBound` for both reductions. The polynomial results are independent of it. |
| An algebraic presentation of the pair, forms and their transport | The passage from abstract algebraic families and derived diagrams to the concrete topological and integration data is outside these propositions. |

The size of a representing singular chain, the winding of a path,
the coefficients of a homology class and the values of polynomial
coefficients do not enter the format or degree.

</details>

<a name="periodtriangulation"></a>

<details>
<summary>Effective semialgebraic triangulation · <code>PeriodTriangulation</code></summary>

[Lean source](../PeriodTriangulation.lean) · [Supporting files](../PeriodTriangulation/)

Import `PeriodTriangulation`. Names below belong to
`SharpPeriods.Triangulating`. The construction works over the
real numbers with arbitrary real coefficients.

**Main results**

* `hardt_verified : HardtClaims` proves simultaneous Hardt
  triviality and triangulation for families in an embedded
  ambient space. It takes sign descriptions for the locus,
  the relative locus and any finite list of additional
  subsets. It returns a finite semialgebraic partition of
  the parameter space, an actual homeomorphism of the
  family over each piece with a product, unions of open
  faces for every label, and a uniform sign description of
  the realization graph. Empty and unbounded fibers are
  allowed. No trivialization or triangulation is an input.
* `triangulations_verified : PairClaims` produces the
  compatible pair and semialgebraic realization used in
  [`PeriodCycles`](#periodcycles). It allows a semialgebraic validity
  guard on the slots. Relative closedness is required only
  on that guard. Both directions of the products are
  jointly continuous.
* `periods_verified : Claims` reduces the sharp cost of
  a transported scalar period on such an embedded pair
  to the weighted integral estimate of [`PeriodVolumes`](#periodvolumes).
  It constructs its own subdivision and finite simplicial
  model. The input still includes a relative homology
  pairing agreeing with integration on semialgebraic
  representatives, continuous semialgebraic coefficients
  on the relevant loci, and scalar continuation. It
  permits coefficients of the initial homology class of
  arbitrary size and monodromy of that class.

**Bounds and partition**

Write `height N j` for `j` iterations of
`levelZero t = 2^((t+1)^4)` starting at `2^20 + N`.
If the sum of slot and ambient dimensions, the number of
extra labels and each sign budget are at most `N`, the
Hardt theorem gives the following bounds.

| Quantity | Bound |
| --- | --- |
| Size of the slot test list and vertex count | `height N (55*m+10)` |
| Number of answer vectors | `height N (55*m+11)` |
| Realization graph test budget | `height N (55*m+18)` |
| Uniform guarded pair cost `geometry N` | `height N (55*N+19)` |

Here `m` is the ambient fiber dimension. The charge bounds
both the number of polynomial tests and their degree. A
fixed answer vector to the slot tests defines a piece.
Pieces may be disconnected. The graph theorem subsequently
uses the connected cylindrical cells in [`PeriodDomains`](#perioddomains).
A subdivision obtained by any further restriction of a
piece retains the same charts.

`geometry_cap` proves `geometry N ≤ periodFormat (55*N)`.
The period cost from a weighted rate `W` is explicitly
`chainCost (integralPrice W) ∘ faceSize ∘ geometry`.
It is monotone and primitive recursive when `W` is.
The theorem keeps the original degree of the cut in the
sharp filtration. For the bound `periodFormat N` on the
period graph of `Embedded` data, [`Stokes.sharp_verified`](../PeriodIntegration.lean)
combines the [elementary triangulation estimate](#periodelementary)
with the [numerical integration bound](../PeriodWitness/Theorem.lean).

**How the construction works**

1. Drop the labels vanishing identically on the current
   fiber, then take the product of the remaining labels.
   For each possible degree and direction there is a
   semialgebraic validity guard. The leading homogeneous
   part and Schwartz–Zippel guarantee success on a
   finite grid, including nongeneric parameter values.
2. On a tilted cylinder, start at a nowhere-zero
   derivative. Between consecutive heights of the
   preceding derivative, minimize the absolute value
   of the next polynomial. Rolle's theorem implies
   injectivity there. The minimizer is unique and
   continuous even if the interval collapses. The
   resulting heights contain every real root in the
   interval. Quantify the entire triangular array in
   one block to avoid a degree-dependent elimination
   depth.
3. Pass ties and signs at the heights and midpoints
   to the induction in one fewer fiber dimension.
   On a barycentric subdivision, affine interpolation
   of heights at the barycenters preserves all ties.
   Continuity propagates a tie to smaller faces, and
   the largest face in a flag detects strict inequalities.
4. Identify coincident vertices of each prism. The
   staircase subdivision is bijective over the base
   and height. Moving the barycentric mass one row
   at a time proves surjectivity. The order prevents
   opposite changes in distinct rows, giving injectivity.
   Transfer the linear bands to the actual heights.
5. Use the compact complex to obtain joint continuity
   of the inverse. Compression into an open cube and
   selection by support then give the unbounded
   semialgebraic family with all its distinguished subsets.

The bounds concern existence and size of real descriptions.
The construction uses classical choice. It does not compute
algebraic coefficients or a sample point from a bit string.

</details>

<a name="periodelementary"></a>

<details>
<summary>Triangulation at fixed dimension · <code>PeriodElementary</code></summary>

[Lean source](../PeriodElementary.lean) · [Supporting files](../PeriodElementary/)

Import `PeriodElementary` for
`SharpPeriods.Elementary.verified : Claims`. The triangulation estimate
is unconditional. [`Witness.integrals_verified`](../PeriodWitness/Theorem.lean)
supplies the integration bound required by the last clause for period graphs.

**Uniform Hardt triviality**

For parameter dimension plus fiber dimension at most `n`, and number
and degrees of tests and number of labels at most `d`, the full cost
is bounded by a polynomial in `d`. Its coefficients and exponent depend
only on `n`. This includes the number of parameter pieces, the number
of vertices, and the graph of the realization. The product respects the
relative boundary and every extra label. In fiber dimension `m`, each
point is supported on at most `m+1` vertices.

- `Heights` and `Sheets` use the signs of all derivatives at three
  heights simultaneously. These signs, the endpoint tests and the
  minimizer relations suffice to recognize each ordered height. This
  keeps the number of eliminated variables independent of the degree.
- `Power` charges only realized sign patterns when projecting. The
  same argument bounds the active sublists needed over the parameters.
- `Sparse` counts vertices in a prism and removes all unused vertices.
  A chain of faces has distinct cardinalities. In a staircase simplex,
  at most one base vertex occurs at two different heights.
- `Induction` tests the interpolation separately on consecutive pairs
  of levels. `Realize` uses affine coordinates on each small support.
- `Hardt` gives `hardt_poly`, the polynomial estimate, and `hardt`,
  an estimate in the period hierarchy. At input bound `s ≥ n, d`,
  the full polynomial cost is at most `Counts.upper 10 s`. If
  `s ≥ Counts.upper 12 n` and `s ≥ d`, one application of
  `levelZero` to `s` suffices.

**Period graphs**

`models`, `slot_models` and `guarded_models` use `Counts.upper 200 N`.
The last two require relative closedness only at the selected slot.
`Periods` proves the sharp conclusion for `Triangulating.Embedded` at
`Counts.upper 498` and at the stated `periodFormat`, assuming
`Volumes.IntegralBound (Counts.upper 252)`. The numerical calculation
includes subdivision, the coefficient and simplex tests, and integration.
It preserves the varying degree of the cut domain.
[`Stokes.sharp_verified`](../PeriodIntegration.lean) combines the
two estimates for embedded pairs and for the pairings constructed
from relative forms.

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

If $m,n\le M$ and $D$ bounds the input list size and the sign
descriptions of the image of $X$ and each simplex graph, then
`bounded_fillers` bounds $|T|$ and each output graph by

$$(2^{20}+M+1+D)^{(L_0^{\circ 8}(2^{20}+M+1))^{200(M+2)}} .$$

This is polynomial in $D$ at fixed $M$. For
$t\ge L_0^{\circ 12}(2^{20}+M+1)$ and $D\le t$ the bound is
at most $L_0(t)$. The finer `fillers_slots` adds
$64m+133n+192$ to the exponent index of an existing elementary
budget. In `fiber_fillers` the locus is an arbitrary embedded
semialgebraic family. Specializing its base point does not
increase the graph degree. The parameter dimension does not
enter the exponent.

**Why the subdivision bound is uniform**

1. Triangulate the target with the compact trace of the input
   as a label. The barycentric core contains this trace and
   induces an isomorphism on ordinary singular homology.
   Arbitrary open and unbounded semialgebraic sets are allowed.
2. Pull back each closed target face through the input simplices
   composed with the terms of one barycentric subdivision.
   Triangulate the standard simplex compatibly with all these
   closed sets and its own boundary faces.
3. Fill the oriented boundary of each source face in its finite
   simplicial model, starting at dimension zero. These
   parametrizations determine a chain transformation. In the
   barycentric subdivision all terms obtained by deleting
   vertex $i\gt 0$ cancel for each $i$ separately. Only deletion
   of the first vertex contributes to the boundary. Thus the
   transformations in successive dimensions need agree along
   just one face. A coning homotopy compares the result with
   the original chain.
4. Every new term is contained in a single closed target
   simplex. Round its vertices, straighten and cone the
   difference inside that face. The remaining bounding cycle
   is finite and has a finite simplicial filling. Restricting
   calculations to the coordinates of each occupied face bounds
   the number of variables in every projection independently
   of the number of vertices.
5. Take the union of the supports of fillings of a basis of
   the space of boundaries supported in $S$. Its dimension
   is at most $|S|$.

**Scope**

The theorem controls chain support and graph complexity for
ordinary singular homology with complex coefficients. It does
not bound coefficient sizes or give a decision procedure for
whether an input cycle bounds. The theorem uses
`PeriodElementary.Hardt` for the two triangulations and
[`PeriodCycles`](#periodcycles) for the comparison with finite chains.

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

`Secant` combines two maps $g,f$ as $x\mapsto(g(x),(f(x)-g(x))/\delta)$
when their uniform distance is at most $\delta$. This map has a fixed
compact target and a sign budget bounded by the sum of the two original
budgets. The two linear projections differ by a factor of $\delta$.
`integral_stable` compares the pulled back coefficients on the
common target. No bound for the derivatives of the original maps enters
the estimate.

`Body` through `Budget` construct Lasry–Lions regularizations coordinate
by coordinate. The minimizing and maximizing variables both range over
a fixed compact convex set. The quadratic penalties give a Lipschitz
derivative and uniform convergence. Eliminating the two blocks of
optimization variables gives one sign budget for every scale.

`Slice` through `Divergence` integrate partial derivatives by Fubini
and the fundamental theorem for absolutely continuous functions. The
orientation calculation uses the wedge with the sum of the coordinate
differentials. `Pullback` applies Mathlib's exterior derivative chain rule
at almost every point. `Limit` passes the identity to the continuous map
and all its faces, using stability. `Boundary` identifies the affine faces
with the face operators of Mathlib's standard simplex.

**Relative integration**

`Tame` through `Polyhedron` show that the subdivision, rounding and
cone homotopies preserve semialgebraic singular chains. For a particular
chain, the union of the images of its finitely many simplices is compact
and semialgebraic. `Anchor` and `Select` use this set as an extra label
in a triangulation. It then lies entirely in the barycentric core, where
finite simplicial chains already compute ordinary relative homology.
`Homology` transfers the resulting filling to the original fiber.
The fiber may be unbounded and the boundary need only be relatively closed.

`ClosedPair` requires ambient $C^1$ forms locally at the relevant
points, closedness of the top form on the fiber, and equality to the
exterior derivative of the correction on the boundary. For degree zero
the relative restriction is zero. `Agrees` tests identities after pullback
by analytic germs in the locus. `Agrees.of_polynomials` gives a sufficient
criterion in terms of the common kernels of the differentials of defining
polynomials. `integration_pairing` proves existence and uniqueness
of a complex-linear functional equal to the top integral minus the
correction integral on the boundary of every tame relative cycle.

**Scope of the period conclusion**

`Differential` includes a bound on the semialgebraic descriptions of the
family and its form coefficients. It constructs the pairing on each valid
fiber. `Given` uses this pairing and the scalar continuation condition
from [`PeriodCycles`](#periodcycles). The class may have monodromy. The format is
`Triangulating.format (integralPrice W)` for a monotone primitive-recursive
weighted integral profile $W$. The degree of the branch domain remains
unscaled in the sharp filtration.

The [volume theorem](../PeriodWitness/Theorem.lean) supplies the
weighted estimate. [`Stokes.sharp_verified`](../PeriodIntegration.lean)
gives the period bounds for `Triangulating.Embedded` and `Given`
at both `periodFormat` and `Counts.upper 498`. These bounds require
the specified presentation. The [geometric comparison](#periodgeometriclanguage)
for arbitrary pairs gives no size bound for constructing one.

</details>

<a name="periodforms"></a>

<details>
<summary>Rational differential forms on an embedded pair · <code>PeriodForms</code></summary>

[Lean source](../PeriodForms.lean) · [Supporting files](../PeriodForms/)

[`SharpPeriods.Forms.lists_verified`](../PeriodForms/Lists.lean) gives the paper’s
bounds for lists of forms with polynomial numerators and denominators
in ambient fiber coordinates. It also gives the format
$L_0^{\circ 509}(2^{20}+N)$. For separately specified coordinate
maps and coefficient graphs see [PeriodIntrinsic](#periodintrinsic).

On a fiber, write the local forms as $p_i/q_i$. Wherever the
nonvanishing patches cover, the [ambient representative](../PeriodForms/Charts.lean)
is

$$\frac{\sum_i q_i p_i}{\sum_i q_i^2}.$$

The $q_i$ are real. Terms with $q_i=0$ contribute zero without
evaluating the corresponding rational form. Agreement is required
only on [tangent frames](../PeriodForms/Tangents.lean) along analytic germs into
the fiber. [Restricted agreement](../PeriodForms/Restricted.lean) persists under the
exterior derivative. [The relative identities](../PeriodForms/Pair.lean) give the
pairing on ordinary relative singular homology by Stokes’ theorem.

[Family.lean](../PeriodForms/Family.lean) imposes the differential identities and
closedness of the boundary at the slots used by the branch.
[Guard.lean](../PeriodForms/Guard.lean) and [Bounds.lean](../PeriodForms/Bounds.lean) control the
semialgebraic tests needed to evaluate the representatives.

</details>

<a name="periodaffinerings"></a>

<details>
<summary>Periods on diagrams of affine complex points · <code>PeriodAffineRings</code></summary>

[Lean source](../PeriodAffineRings.lean) · [Supporting files](../PeriodAffineRings/)

Import `PeriodAffineRings`. The namespace is
`SharpPeriods.AffineRings`.

* `affine` chooses generators of any finite-type complex algebra.
  `Affine.locus_iff` and `Affine.fiber_iff` identify the coordinate
  loci with actual complex points annihilating an ideal, optionally
  over a prescribed point of the base.
* `layout` makes these choices for all rings in a finite diagram.
  `Layout.geometry` and `Layout.realize` construct the semialgebraic
  diagram and the evaluations needed by [`PeriodHartshorne`](#periodhartshorne).
* `Layout.pairing`, `Layout.evaluates` and `Layout.unique`
  characterize the pairing by integration of every finite
  representative of the completed class.
* `Layout.definable` gives definability for scalar continuation
  in the semialgebraic integral reduct. `Layout.uniform` bounds
  all such graphs with the same algebraic class by
  `Counts.upper 582 (max N d)`. The constant `d` depends on
  the algebraic data and the class. The cut domain and initial
  Betti class may vary.
* `consequences` works in caller-chosen coordinates.
  `verified` gives the result directly from finite generation.

The weights are constants from the complex numbers. Weighted
two-step pullbacks cancel on the coordinate algebras.
`Layout.pull_cancel` proves cancellation of the topological
diagram after every pullback, including along paths.
The Noetherian property supplies finite equations for the
ideals. Polynomial representatives give smooth ambient
extensions, even for nonreduced ideals and singular fibers.

The cohomology used here is the completed total de Rham
complex of the given rings and ideals. There is no assertion
that an arbitrary diagram computes a specified global pair.

</details>

<a name="perioddiagram"></a>

<details>
<summary>Periods of finite diagrams · <code>PeriodDiagram</code></summary>

[Lean source](../PeriodDiagram.lean) · [Supporting files](../PeriodDiagram/)

Import `PeriodDiagram`. The declarations in this tree belong to
`SharpPeriods.Diagram`.

**Results**

`verified` collects the graph, comparison and inclusion theorems.

* `periods` proves `Conclusion Embedded Boxes.periodFormat` given
  `Volumes.IntegralBound (Counts.upper 252)`. The conclusion gives a
  single effectively sharp filtration, the stated analytic graph bound
  and the original degree in the sharp filtration. `periods_small`
  uses 538 iterations of the paper's level-zero function.
* `Embedded.cost` has a variable volume bound. A bound of
  `Counts.upper j` gives the analytic format `Counts.upper (286+j)`.
* `Geometry.pairing` constructs the unique integral pairing of a
  fiberwise cocycle, and `Geometry.linear` proves linearity on
  cycles. `Forms.Differential.cocycle` tests the equation on tangent
  vectors using local extensions of the arrows. `Geometry.deRham`
  and `Geometry.embedded` supply a pairing and an input for the graph
  theorem.
* `included` puts the diagram language in any reduct containing the
  semialgebraic integral language, independently of the volume bound.

The geometric format in this tree bounds the ambient dimensions,
number of nodes, simplex degree, arrow multiplicities and polynomial
sign budgets for the node loci, arrow graphs, valid slots and form
coefficients. The input permits arbitrary complex constant weights
and uses ordinary singular chains with complex coefficients.
The coefficient relation and branch cuts have a separate degree.
`Pairing.flat_continuation` applies to flat sections.
`Pairing.Initial.continuation` permits monodromy of the class
when the scalar continuation is single-valued.

**Proof**

1. `Total`, `Normalize` and `Image` define the graded differential,
   verify its square using formal cancellation of two-step composites,
   and correct chains one column at a time. Corrections of fillers
   establish injectivity on homology.
2. `PrismSeed`, `PrismCount` and `Rates` construct a natural affine
   prism, count its terms and prove the two column recursions.
   `Composition` and `Specialize` apply the homotopies to a single
   chain in the product indexed by the parameters. Its coefficients
   are fixed before specialization. The node homotopies need not
   intertwine the arrows.
3. `Trace`, `Input`, `Charge` and `Motion` bound the sign tests for
   the joint simplex maps. `Descend`, `Forms` and `Tangent` derive
   invariance of the integral by Stokes and the cocycle equations.
   In total degree k the column k+1 contributes an equation on
   vertices even though it contributes no form.
4. `Joint` proves joint continuity from a compact model of the
   compressed graph. `Partition`, `Slots` and `Cover` refine the
   Hardt products and the composite equality tests into open faces
   with controlled contractions.
5. `Represent` and `Periods` use finite core representatives and
   the bounded fillings in [`PeriodFilling`](#periodfilling). The exponent for a
   filling depends on the dimension. This lets all columns share
   one elementary bound. `Expansion`, `Branch` and `Template`
   sum the resulting simplex moments and price the cut domain.

The proof constructs a representative of each initial class at the
chosen starting point. It does not need a table of basis cycles at an
algebraic sample. It makes no assertion that a resolution diagram for
a singular variety can be found from its defining equations at the
same cost.

</details>

<a name="perioddiagramhomology"></a>

<details>
<summary>Rational diagram homology · <code>PeriodDiagramHomology</code></summary>

[Lean source](../PeriodDiagramHomology.lean) · [Supporting files](../PeriodDiagramHomology/)

Import `PeriodDiagramHomology`. The declarations are in
`SharpPeriods.Diagram`.

`homology_verified` gives the comparison with the rational
semialgebraic chains in the appendix. A `Geometry` with rational
weights has this comparison on every valid fiber in every
homological degree.

* `System.Supported.qChains` consists of the homogeneous chains
  supported on the specified simplices with rational coefficients.
  The coefficients use their images in the complex numbers.
  `qBoundaries` takes the differential of these rational chains
  in degree one higher. `QBetti` is the rational quotient of
  cycles by boundaries.
* `Geometry.complexify` gives a complex linear equivalence from
  the complexification of this homology to ordinary complex
  homology. The tensor product has the scalar factor on the left.
  `conversion` maps to the cycle classes used by the graph theorem.
  `tensor_pairing` computes the induced linear functional on pure
  tensors.
* `System.Morphism.natural` proves compatibility with maps of
  diagrams. `Geometry.agrees_iff` compares transport by the two
  endpoint inclusions when the arrows cancel formally on the path.
  The forward implication `travels` also works without this extra
  hypothesis. `Pairing.from_tensor` and `Pairing.tensor_iff`
  apply the comparison to scalar continuation.

The proof expands the coefficients of each finite chain in a
rational basis of the complex numbers. Rational coordinate
projections commute with the total differential. A projection
fixing 1 converts any tame filling of a rational boundary to a
rational filling on the same support. This gives injectivity.
Surjectivity uses the supported representatives from
[the finite diagram theorem](#perioddiagram).
No choice of basis enters the formula for the comparison map.

</details>

<a name="perioddiagramatlas"></a>

<details>
<summary>Charted finite de Rham diagrams · <code>PeriodDiagramAtlas</code></summary>

[Lean source](../PeriodDiagramAtlas.lean) · [Supporting files](../PeriodDiagramAtlas/)

Import `PeriodDiagramAtlas`. The graph theorems are in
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

**Hypotheses**

A `Diagram.Shape` gives finitely many nodes arranged in columns.
Each arrow lowers the column by one. A `Scheme` gives the node
loci and arrow graphs in real coordinates. Its `valid_grouped`
theorem characterizes admissibility by continuous maps with exactly
those graphs and formal cancellation of their two-step composites.
`Diagram.Grouped.rational` accepts groups of equal composites with
vanishing sums of rational coefficients. The estimates allow complex
constant weights. They do not need a bound on the heights of those
constants or on columns beyond the relevant degrees.

`Sections` gives the used slots, a homogeneous chart cocycle on
each such slot and a proof of admissibility there. No formula for
the set of used slots is required. `Sections.existence` and
`Sections.evaluates` characterize the resulting pairing by the
integrals over tame representatives. `Diagram.Branch.continued`
expresses scalar continuation along paths in a branch. See
[the embedded diagram theorem](#perioddiagram) for
the transport and degree conventions.

`Sections.Syntax` bounds the degree, numbers of nodes and arrows,
real dimensions and the sign trees of the loci. Arrow graphs can be
given directly or by a finite list of charts with sign trees or
rational formulas. Local forms are given by
`Intrinsic.Atlas.Syntax`. These descriptions include separate
coordinate and coefficient graphs. The scalar continuation,
coefficient relation and cuts are separate from this template.
For a singular pair the identification of the supplied diagram
pairing with the desired period and its transport still belongs
to the presentation.

**Proof**

1. `Feasible` tests coverage, functionality, the prescribed target
   and fiberwise continuity. `Validity` refines the slots by the
   coincidence patterns of the composites and tests cancellation.
2. `Scalars` realizes each local cocycle using the smooth gluing in
   [`PeriodIntrinsic`](#periodintrinsic). It turns every simplex in a moving cycle into
   a scalar integral description. Neither the smooth extensions nor
   the partition of unity have to be semialgebraic.
3. `AtlasInput` compares the resulting sum with the chosen branch
   along a path, using equality of the transported classes only at
   its endpoints. It keeps the branch degree separate.
4. `Template` derives each sign budget from the supplied syntax.
   The umbrella theorem combines these bounds with the volume
   theorem. The proof uses 5 iterations for syntax, 44 for arrow
   validity, 289 for reduction, motion and the chart integrands,
   40 for summation and 252 for integration.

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

`SharpPeriods.GeometricEvaluation.verified` collects three statements.

* For an algebraic diagram, `integrates` evaluates the comparison map on an ordinary cycle with semialgebraic simplices. The answer is the sum of their integrals, with the coefficients of the cycle. `represents` constructs an ordinary cocycle with those prescribed values on the tame simplices.
* For a closed relative form on a smooth affine family with empty marking, `actual_period` evaluates the intrinsic scheme pairing in the categorical fiber. If a cycle is presented by a chain in a complex affine model of the fiber, the value is the integral of the base-changed form. The proof compares regular functions and their derivatives almost everywhere on each simplex.
* `tame_rep` gives a semialgebraic chain representing any absolute class of a complex affine algebraic set, in any degree including zero.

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

For the chosen diagram `A` of affine intersections,
`A.Cohomology p k` is the cohomology of the relative
completed algebraic de Rham complex in a polynomial
embedding, with the signed Čech and relative differentials.
[`PeriodHomotopy`](comparison.md#periodhomotopy) compares polynomial embeddings. The
Betti input is ordinary complex relative homology of the
complex points of the *scheme-theoretic* fiber. The
functional `A.period` is uniquely characterized by actual
integrals on all tame representatives. It is independent
of the representative in each complex.

A `CoverMap` is a morphism of pairs over a morphism of
bases that respects the labeled covering opens. The
contravariant semilinear map on the intrinsic classes is
adjoint to the covariant regular map on Betti classes.
`Pulled.cover` constructs the inverse-image cover under
a morphism of affine bases. `Pulled.period` uses the
canonical isomorphism of scheme fibers. It does not
require an isomorphism on de Rham cohomology of the total
families.

`Parameterized` permits real parameter incidence with
quantified semialgebraic tests and uses slots that come
from complex points. `Regions.continued_iff` identifies
the transport requirement with endpoint agreement in
relative homology over each actual path, equivalent
to transport in any product trivialization along that
path. `Regions.initial` allows monodromy of the class
if the continued scalar is path-independent.

`Parameterized.estimate` has a budget from the equations
and representatives, independent of the Betti class and
the branch relation. `Schemes.sharp` gives the sharp
filtration for these generators with the format of
Theorem 1.1 and unscaled branch degree. `Schemes.included`
also gives first-order definability, with real parameters,
from the graphs of semialgebraic integrals and their
absolute convergence loci.

These results use a specified finite intersection diagram
and the Hartshorne–de Rham complex over the base.
They do not identify that complex with every
mixed-Hodge-module realization or establish a variation
of Hodge structure on a singular family.

</details>

<a name="periodschemes"></a>

<details>
<summary>Complex schemes and algebraic period diagrams · <code>PeriodSchemes</code></summary>

[Lean source](../PeriodSchemes.lean) · [Supporting files](../PeriodSchemes/)

This development starts from Mathlib morphisms of schemes over
`Spec ℂ`. Its main statements are in `SharpPeriods.Schemes`.
`verified` packages the topology, transport and cost theorems.

**Complex points and the topology**

A point is a morphism over the ground field. `closedPoints`
agrees with Mathlib's equivalence with closed points for a
scheme locally of finite type. Use `open scoped SharpPeriods.Schemes`
for the complex topology. It is the final topology from affine
test schemes with the topology of pointwise convergence on
their complex characters. It agrees with any system of affine
generator coordinates. `along_embedding` and `closed_embedding`
describe open and closed immersions.

`pullHomeo` identifies the complex points of a scheme fiber
product with the topological fiber product. The proof applies
to arbitrary schemes over the ground field. On compatible
affine neighborhoods, a continuous family on a space `W`
induces morphisms from the spectrum of the ring `C(W,ℂ)`.
The two maps to the base agree because they agree on all
evaluation characters. This gives the local continuous lift.

**Relative Betti classes and transport**

`fiber` and `fiberMap` are actual scheme pullbacks. `betti`
uses Mathlib relative singular homology with complex
coefficients on the corresponding complex points. For a
locally finite-type base every complex point is a closed
immersion. `Canonical.iso` is the algebraic fiber isomorphism
for change of base. `Canonical.rebase_eq` proves agreement
of its induced homology map with the topological comparison.
`transport_verified` identifies the transport relations in
both directions along paths, also on singular fibers. Here
transport means equality after inclusion into the pullback
pair over the path. No uniqueness on arbitrary singular
families is asserted.

**Affine diagrams**

`finite_type` constructs a finite affine open cover and its
intersection diagram for a separated finite-type morphism
over a finite-type affine base, with any closed relative
subscheme. An affine diagonal or individually affine
intersections also suffice. `Regions.covering` uses the
coordinate rings of the actual intersections, including
those in the relative subscheme, with their maps over the
base ring. The nested maps compose by their universal
properties. `Regions.atlas` identifies these algebraic maps
on complex points with the inclusions in the topological
cover. `Regions.geometry` gives finite sign descriptions.
`local_diagram` works after any affine change of base, and
`Local.travels` compares the endpoint classes with those of
the original scheme fibers.

**Changes of coordinates and graph costs**

Without an affine diagonal, `Chart.exists_change` still
describes the entire overlap by finitely many coordinate
fractions on principal open sets. The construction uses a
finite basic open cover and a common denominator on each
member. `Frame.homeo` identifies the resulting glued space
with the original complex points, preserving the projection
and the closed pair. `Frame.bounded` gives a finite budget
for all these data over a semialgebraic base guard.

`chart_periods` takes bounded local forms satisfying the
regularity and cocycle identities, and bounds the graph of
the scalar continuation on the scheme itself. The bound on
the affine data includes their explicit equations and
coordinate fractions. `sharp_cech` gives the sharp filtration
with unscaled branch degree and the format of Theorem 1.1.
The analytic estimate comes from `Witness.integrals_verified`.
The algebraic generation of the cocycles is treated separately
from this topology and graph-cost construction.

</details>

<a name="periodalgebraicpairs"></a>

<details>
<summary>Ordinary relative periods on algebraic pairs · <code>PeriodAlgebraicPairs</code></summary>

[Lean source](../PeriodAlgebraicPairs.lean) · [Supporting files](../PeriodAlgebraicPairs/)

Import `PeriodAlgebraicPairs`. The main results are in
`SharpPeriods.AlgebraicPairs`.

* `ClosedPair.graph_bound` applies to every pair of ideals
  `whole ≤ part` in a finite-type complex algebra over a finite-type
  base. The input class belongs to the cone of restriction of
  completed relative de Rham forms. The Betti side is ordinary
  singular homology of the pair of zero loci in each fiber.
  `ClosedPair.canonical` constructs the diagram, its forms and
  its comparison with the pair from the algebraic data.
* `Covering.Atlas.bounded` applies to the affine intersections of
  a finite cover of a general family. An `Atlas` embeds their
  complex points into the pair, with prescribed images and
  compatibility on nested intersections.
* `Covering.Atlas.comparison` and `ClosedPair.comparison` construct
  the unique complex linear map from the base change of algebraic
  cohomology at a complex point into the dual of ordinary
  relative Betti homology. Its values are characterized by
  integration for every representative.
* `consequences` includes equivalence of transport on the cover
  and on ordinary relative classes along all paths in use.
  `verified` collects the affine, cover and filtration results.

**Quantifiers**

`Bounded U p d` fixes the pairing and allows the domain, labels,
parameter dimension, polynomial tests, scalar continuation and
output coordinates to vary. The constant `d` depends on the
algebraic class and the rings. The degree is polynomial in the
test budget at fixed dimensions. The same graph is definable in
every reduct admitting semialgebraic integration.

The separate language `Given` charges the diagram and finite
representatives to the template. `periods` gives the stated
period filtration for that language. `Formal.definable` and
`included` give qualitative definability without such a charge.

**Geometry**

In `SharpPeriods.AffineRings`, `Point A` is the space of complex
algebra homomorphisms to ℂ. Use `open scoped SharpPeriods.AffineRings`
for the topology of pointwise convergence. `Affine.homeo` identifies
the zero locus of an ideal with the Euclidean coordinate locus.
`quotientHomeo` and `onLocus` identify points of quotient algebras.
`Away.homeo` and `Away.embedding` identify a localization with a
principal open subset.

The proof constructs an integration map. It does not assert
that this map is an isomorphism or that the completed complex
coincides with a particular mixed Hodge module.

</details>

<a name="periodembeddings"></a>

<details>
<summary>Compatible algebraic embeddings of intersections · <code>PeriodEmbeddings</code></summary>

[Lean source](../PeriodEmbeddings.lean) · [Supporting files](../PeriodEmbeddings/)

Import `PeriodEmbeddings`. The namespace is `SharpPeriods.Embeddings`.

* `generators` chooses a finite polynomial presentation of every
  coordinate algebra. `Generators.ambient` enlarges the variables
  at each intersection to include all the generators on its faces.
  `Generators.smooth` proves smoothness of every ambient algebra over
  the base. Face maps are renamings of variables.
* `Generators.closed` proves that the maps to the original algebras
  are surjective with the required inverse images of the ideals.
  `Generators.atlas` gives an atlas of the same topological pair.
* `Hom.induced` is the action on completed cohomology.
  `Hom.natural` proves naturality on ordinary Betti classes for
  morphisms of pairs commuting with the charts.
* `Generators.restriction` identifies the ambient period with the
  period of the restricted class. `Generators.independent` compares
  two choices of generators, even if the loci are singular.
* `verified` collects the existence, lifting and period assertions.

For naturality the map on points preserves tame simplices, by
polynomial substitution and projection. Tangent evaluations agree
almost everywhere on each simplex. The resulting integral identity
descends to the total homology and commutes with augmentation to
ordinary relative homology.

The claim about integration uses no surjectivity or injectivity
of the map from ambient completed forms to forms on a singular
coordinate algebra.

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

The pair may be any topological space and any subset, with a finite
relatively open cover. No acyclicity of the intersections or
closedness of the subset is required. `Cover.Atlas.equiv` compares
total homology with ordinary relative singular homology of the pair.
The linear map on total cycles is onto and its kernel is exactly the
total boundaries. [`PeriodCycles`](#periodcycles) identifies the ordinary theory with
Mathlib relative singular homology. Subdivision works simultaneously
on a cycle and its bounding chain. The horizontal contraction can
use vertex zero for a singular simplex entirely in the relative part.

The nodes may be realized in independent spaces. A
`Family.Realization` identifies their incidence spaces with chart
intersections over the parameters in use. `Family.Realization.travels`
identifies both transport relations by applying the comparison to
the pair pulled back over an entire path. `Values.continuation`
preserves path independence of the scalar without imposing trivial
monodromy on the homology classes.

**Computing the pairing**

`cocycle_iff` expresses the diagram equation by the usual alternating
deletions. A `Presentation` constructs a unique ordinary complex-linear
pairing whose value is the sum of the actual Bochner integrals on any
semialgebraic total cycle representing the class. Every ordinary class
has such a representative. The integrands use the pulled-back forms
and the independent barycentric coordinates of each simplex.

`Cohomologous.equal` and `LocallyCohomologous.realizes` prove
independence from a total coboundary. `Refinement.classes_project`
identifies the signed chain map of an arbitrary refinement with the
canonical isomorphism. `Change.weight_eq` computes its permutation
sign and gives zero for repeated vertices.
`Refinement.Compatible.same_periods` permits both refinement and an
additional total coboundary. The comparisons are tested on tangent
germs and allow singular loci.

**Affine coordinates and quantitative statements**

The following constructors give a diagram geometry without a separate
hypothesis on cancellation, representatives, transport or period cost.
Here j counts iterations of the elementary bound in `Cycles.Size.height`.

| Initial data | Constructor | Output index |
| --- | --- | --- |
| Chart embeddings, pairwise transitions, relative parts | `Family.Charts.Bounds.geometry` | j + 6 |
| Euclidean charts with an open gluing relation | `Gluing.Input.geometry` | j + 8 |
| Compatible regular fractions on principal open sets | `RegularGluing.Bounded.geometry` | j + 13 |
| Complex fractions and constructible complex loci | `ComplexGluing.Bounded.geometry` | j + 14 |

Each constructor also has a `presentation` version taking the
bounded local forms and their cocycle identities. The last three
construct the underlying topological space and the pair. The fractions
determine the continuity and openness of the coordinate changes.
Realification at most doubles the polynomial degree.

`Given.definable` is unconditional over expansions defining
semialgebraic integrals. In particular the graphs are definable from
the smooth absolute periods of [`PeriodSphere`](#periodsphere). `periods` gives the
original format and unscaled degree for quantified branch data under
`IntegralBound (Counts.upper 252)` and the stated iteration budget.
`conclusion_small` gives a smaller format bound for any specified
integral rate. At this interface regularity and the closedness equations
are properties of the supplied local forms. Existence of representatives
of arbitrary scheme-theoretic de Rham classes is a separate question.

</details>

<a name="periodhartshorne"></a>

<details>
<summary>Periods of completed algebraic classes · <code>PeriodHartshorne</code></summary>

[Lean source](../PeriodHartshorne.lean) · [Supporting files](../PeriodHartshorne/)

Import `PeriodHartshorne`. The namespace is
`SharpPeriods.Hartshorne`. The input is a finite diagram of
ambient coordinate rings, ideals, and pullbacks preserving the
ideals. The loci themselves can be singular.

**Results**

* `Algebras.squared` and `Algebras.complex` give the total complex
  if the weighted two-step maps cancel on the ambient rings.
* `Realization.cocycle` turns a completed algebraic cocycle into
  a chart cocycle on the loci. `Realization.invariant` proves
  independence of the lifts and of the cocycle within its class.
* `pairing`, `evaluates`, `unique` and `functional` assign an
  intrinsic Betti functional to each completed class.
  `Evaluates` tests every representative on every tame total cycle.
* `Formal.definable` gives graph definability in any reduct
  admitting semialgebraic integration. `Given.price` gives the
  graph bound at `Counts.upper 582 N` for a priced presentation.
  `periods`, `periods_small` and `included` extend these results
  to the languages generated by the corresponding branches.
* `verified` assembles the main assertions.

**Finite representatives**

Each completed form has a finite lift to the free module of
words modulo the square of its ideal. Evaluation uses the
value of the coefficient and the determinant of the tangent
derivations on the entries of each word. Reduction modulo
the ideal determines this value. Reduction modulo the square
determines the exterior derivative on the locus.

A `Realization` reads ring elements on each node over the
parameter slots in use. The evaluations are ring homomorphisms
there. Base elements are constant along each fiber. Local
twice continuously differentiable extensions let the tangent
derivations be computed in an ambient space. Multiplication
and pullback identities only have to hold on the loci.
The comparison includes the final horizontal equation in
column one beyond the degree.

**Scope of the bound**

The charge includes the geometry of the diagram and the
widths and sign descriptions of the finite representatives.
It does not estimate the complexity of finding a representative
of a class from equations of a singular family. These results
construct a period map. They do not assert a de Rham comparison
isomorphism or identify higher direct images of sheaves.

</details>

<a name="periodbetti"></a>

<details>
<summary>Betti transport and scalar monodromy · <code>PeriodBetti</code></summary>

[Lean source](../PeriodBetti.lean) · [Supporting files](../PeriodBetti/)

Import `PeriodBetti`. The namespace is
`SharpPeriods.Variation.Paths`.

**Along a path**

* `travels` proves unique transport along a path of
  scheme points covered by local products of pairs.
  `moving` is the linear equivalence between homology at
  any two times. `segment` proves compatibility with
  transport along any subpath. `compose` and `reverse`
  handle path composition and reversal.
* `of_smooth` constructs a coordinate neighborhood at any
  smooth point of a finite-type affine base with a local
  product of pairs. `Regular` only asks for these data at
  the points of the path.
* For a basis of relative cohomology, `Along` is the
  condition that the vector along the path comes locally
  from analytic solutions of the intrinsic dual
  Gauss–Manin equations. `corresponds` identifies it with
  evaluation on the moving Betti class for every initial
  period vector. The vector may have monodromy.
* `verified` proves existence and uniqueness of both
  continuations, agreement of the functionals on every
  cohomology class at every time, and equivalence of
  bijectivity of comparison at the endpoints.
* `conjugate` constructs commuting linear isomorphisms
  on the Betti and dual sides of the comparison map.
  `comparison_iff` propagates injectivity and surjectivity
  separately. `travels_iff` uses injectivity at one point
  to characterize transport by horizontal continuation.
  `arbitrary` uses surjectivity at one point to admit any
  initial dual vector.

To prove uniqueness of transport, paste the projections
of local products over consecutive subintervals, adjusting
by a constant homeomorphism at each join. The resulting
map of the entire pullback to the initial fiber restricts
to an isomorphism of pairs on every fiber. Consequently
all fiber inclusions induce injections on homology.
Existence follows by lifting locally and propagating the
equality of the two included classes. This argument uses
continuous paths and does not require the path to be
semialgebraic.

**Scalar periods**

`Scalar.initial_iff` compares the intrinsic continued
period with horizontal continuation of a genuine initial
period vector at one point of each labeled parameter
component. Only the designated scalar must be independent
of continuation. `Scalar.estimate` gives its sharp graph
charge and definability in any structure containing the
semialgebraic integral graphs. `Scalar.arbitrary` admits
an arbitrary initial vector under surjectivity of
comparison at a single point of each component.

The proof does not derive a basis, a local product or a
one-fiber comparison isomorphism for general families.
The transport and graph estimates for actual initial
cycles do not require injectivity or surjectivity.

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

Import `PeriodCovariant`. The combined theorem is
`SharpPeriods.Variation.Covariant.verified : Claims`.
Its geometric and finiteness hypotheses are quantified
inside the statement. The other names below are relative
to `SharpPeriods.Variation.Covariant`.

**From a class to a period function**

1. Choose a finite affine cover of the scheme pair over
   a finite-type affine complex base with coordinate
   ring `K`. The morphism is separated and locally
   of finite type and the relative locus is a closed
   immersion. Use the formal relative de Rham cohomology
   of the intersection diagram in any degree. The
   cycle side uses ordinary relative singular homology
   of the actual complex scheme fibers with complex
   coefficients.
2. Choose a finitely generated `Subsystem` of classes
   stable under the Gauss–Manin actions of the complex
   derivations of `K`. Use `whole` if the relative
   cohomology module is finite. By `contains`, it also
   suffices to know that the designated class has finite
   orbit. The subsystem need not come with a basis.
3. Around each used base point take a smooth base and
   a local topological product of pairs. The coordinate
   patches are derived in [`PeriodSmoothBase`](comparison.md#periodsmoothbase). The
   periods of a parallel Betti section satisfy the
   covariant derivative identity by `Subsystem.solves`.
   For an arbitrary path, `Subsystem.corresponds`
   identifies the resulting horizontal dual functional
   at each time with evaluation on the moving cycle.
   `Square.transport_eq` proves homotopy invariance.
4. Prescribe an initial cycle in each labeled path
   component of the parameter-and-slot domain. Require
   the scalar germ to return to itself after each based
   loop. By `Subsystem.monodromy`, this is equivalent
   to path independence of the scalar germ at every
   reachable endpoint. The cycle and other periods can
   have monodromy. `Subsystem.price_from_loops`
   constructs the value function and bounds its
   graph in Ψ without taking a value graph as input.
   `Subsystem.nullhomotopic` handles domains where
   the relevant loops contract.

The price is also available as `Subsystem.estimate`
when the designated scalar values are given.
`Subsystem.initial_iff` connects this condition to
the continuation of actual Betti periods. Write
`a = E.base.dim`, `b` for the parameter dimension,
`j` for the number of auxiliary variables in the
quantified domain description, and `P` for its tests.
With `T = Counts.upper 582 (max (b+a+2) (A.size p E z))`,
the projected graph has Ψ format `T` and degree

```
(T+3) * (testBudget P + T + 2)^cadExponent (b+a+j).
```

The graph is also definable in every structure containing
the semialgebraic integral graphs. To obtain the sharp
format and degree and the bound on zeros, apply
`AlgSphere.Bounds` in
[`LocalPeriods.FullConclusion`](#periodlocalperiods)
to the presentation `Subsystem.parameterized`.

**Comparison, relations and scalar germs**

`comparison` constructs the semilinear functional on
all relative classes associated to each Betti class.
It is complex-linear in the Betti class. `canonical`
identifies the systems on unrelated affine covers,
preserving the connection and period values.
`Isomorphism.continuation_iff` transports arbitrary
horizontal dual germs across this identification.

On generators of a finite module there is a system
of analytic linear equations. The corresponding
matrices need not have zero curvature. The algebraic
relations among the generators also form a finite
module. Their evaluations on any one-coordinate
solution satisfy a companion system by the Leibniz
rule. Invertibility for each one-coordinate equation
preserves the vanishing of all these relations in
both directions. The resulting maps identify the
actual semilinear dual spaces and transport every
existing horizontal section. See `duality` and
`Subsystem.conjugate`.

`Subsystem.comparison_iff` propagates injectivity
and surjectivity separately along regular paths.
`Subsystem.arbitrary` allows arbitrary initial dual
functionals if comparison is onto at a single point
of each component. For actual initial cycles this
extra hypothesis is unnecessary.

`Subsystem.finite_germ` proves that a single finite
list of iterated derivatives of the designated class
tests equality of its scalar period germs at every
suitable point. The proof uses the smallest stable
submodule containing that class. It does not give a
numerical bound for this list or decide equality of
period constants.

**Scope**

The results apply to the intrinsic formal de Rham
model. They do not prove finite generation of every
relative cohomology module, perfectness of comparison
on one fiber, general existence of strata with local
products or identification with the geometric mixed
Hodge module.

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

The [hypothesis](../PeriodCriterion/Products.lean) counts regular real zeros of square
polynomial systems on independent products. The same list can
occur more than once. Free coordinates can be tested on arbitrary
bounded boxes. The bound on unrestricted free coordinates in the
paper suffices, since any such box is a restriction of the same
system. For the ordinary case an [arbitrary real polynomial](../PeriodCriterion/Polynomial.lean)
suffices, with its values rounded up.

* [Clearing a gradient](../PeriodCriterion/Jets.lean) preserves regularity. A [compact
  barrier and perturbation](../PeriodCriterion/Levels.lean) give component bounds for
  Boolean combinations of sign tests. [Truncation](../PeriodCriterion/Truncate.lean)
  only affects free coordinates.
* [Contact rows](../PeriodCriterion/Contact.lean) compare the differential of the graph
  equations with rational functions of the ambient coordinates.
  The error is bounded by a local constant times the graph defect.
  [Rank strata](../PeriodCriterion/Rank.lean) give walls for the compact sources.
* [Table costs](../PeriodCriterion/Charges.lean) keep each graph at degree one and
  format the maximum of its level and arity. [Exponentiation](../PeriodCriterion/Shift.lean)
  uses the general scalar extension of paper 4. The extra coordinate
  needed to write the differential equation is absorbed in the
  decomposition bound. The graph itself costs $(2,1)$.
* [Restriction](../PeriodCriterion/Reduct.lean) retains every ambient price for a
  set expressible in the smaller language and constructs cells
  there. The expression bound holds in every arity, including
  after alternating quantifiers.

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

**Two boundary criteria**

* [Principal.graph_cost](../PeriodGeometry/ProjectivePeriod.lean) starts with a flat
  rational system on a principal open set. It takes a finite
  [projective logarithmic extension](../PeriodGeometry/LogarithmicCover.lean) in
  the original function field, with [residue identities](../PeriodGeometry/ResidueSheets.lean).
  The identities specify split rational annihilators and commutation
  modulo pairs of boundary parameters.
* [Atlas.graph_of_fuchs](../PeriodGeometry/ValuativePeriod.lean) starts with a
  [compact projective alteration](../PeriodAlteration/Atlas.lean).
  At each marked prime, each standard row must satisfy a scalar
  [Fuchs relation](../PeriodGeometry/FuchsTest.lean) in the transverse Euler derivative.
  The polynomial has rational linear factors, and the error is the
  parameter times a regular combination of earlier derivatives.
  The intermediate `Atlas.tame_cover` also accepts a finite full
  lattice preserved by that one derivative, with a split rational
  annihilator on the special fiber.

Both criteria give one scale J for the system and the fixed input
dimensions, degrees and sign budget. The [format and degree
functions](../PeriodGeometry/RecursiveCost.lean) of J are primitive recursive.
The existence proofs use compactness and give no primitive recursive
bound on J in terms of integer input data.

**Steps in the proof**

| Question | Main modules |
| --- | --- |
| How is the valuation ring constructed? | [DiscRing](../PeriodGeometry/DiscRing.lean), [AxisPrime](../PeriodGeometry/AxisPrime.lean), [AxisPlace](../PeriodGeometry/AxisPlace.lean) |
| Why do words of length at most rank minus one suffice? | [Saturation](../PeriodGeometry/Saturation.lean), [LocalLattice](../PeriodGeometry/LocalLattice.lean) |
| How do height-one lattices yield rational logarithmic gauges? | [HeightOne](../PeriodGeometry/HeightOne.lean), [Duality](../PeriodGeometry/Duality.lean), [Hull](../PeriodGeometry/Hull.lean), [LocalFrame](../PeriodGeometry/LocalFrame.lean) |
| Why does one transverse derivative control all directions? | [CommonLattice](../PeriodGeometry/CommonLattice.lean), [MatrixLattice](../PeriodGeometry/MatrixLattice.lean), [AxisEuler](../PeriodGeometry/AxisEuler.lean) |
| How are actual fundamental solutions and monodromy obtained? | [Picard](../PeriodGeometry/Picard.lean), [Fundamental](../PeriodGeometry/Fundamental.lean), [Indicial](../PeriodGeometry/Indicial.lean), [MovingLoop](../PeriodGeometry/MovingLoop.lean) |
| How are monodromy and poles removed? | [MatrixLog](../PeriodGeometry/MatrixLog.lean), [Growth](../PeriodGeometry/Growth.lean), [Removable](../PeriodGeometry/Removable.lean), [Regularize](../PeriodGeometry/Regularize.lean) |
| Where are the graph bounds proved? | [Sector](../PeriodGeometry/Sector.lean), [LocalCost](../PeriodGeometry/LocalCost.lean), [Incidence](../PeriodGeometry/Incidence.lean), [UniformCost](../PeriodGeometry/UniformCost.lean) |

On compact regular interior sets,
[Interior.Rational.compact_cost](../PeriodGeometry/InteriorRational.lean) works even
without flatness. The [real extension argument](../PeriodGeometry/RealExtension.lean)
uses the existing real solution and solves successive ordinary equations.

**Arithmetic input**

[NilModel](../PeriodGeometry/NilModel.lean) records nilpotence of coordinate derivatives
in reductions of a finitely generated differential ring. The
[prime power formula](../PeriodGeometry/FrobeniusRule.lean), [chain rule](../PeriodGeometry/PrimeChain.lean)
and [pullback theorem](../PeriodGeometry/PullPrime.lean) transport nilpotence to an
Euler direction in a model where the scalar derivation equals its
prime iterate. These results alone do not verify the boundary criteria
for any particular period family.

</details>

<a name="periodalteration"></a>

<details>
<summary>Local alterations · <code>PeriodAlteration</code></summary>

[Lean source](../PeriodAlteration.lean) · [Supporting files](../PeriodAlteration/)

The qualitative result in §3.5 is available as
`SharpPeriods.Alteration.verified : SharpPeriods.Alteration.Claims`.
The results apply to every nonzero complex polynomial in arbitrary finite
dimension, including dimension zero.

- `bounded_alteration` gives one finite list with compact lifting and a
  finite bound on the order. `CompactLifting.sequences` gives the
  subsequence formulation in the paper.
- Each `Chart` records a nonsingular square polynomial coordinate system
  on an open domain, a polynomial projection, a polynomial unit and
  an exact monomial factorization. The image of every open patch
  meeting the chart has interior. By `Chart.good_iff` the locus
  where all parameters are nonzero is exactly the complement of
  the pulled-back divisor.
- `branch`, `Chart.normal_at` and `Chart.order_line` identify the
  local factors and the exact order seen along a diagonal parameter
  line through any chart point.
- `Projective.atlas` gives finitely many compact sources. Their good
  loci cover the whole principal open, including unbounded subsets,
  through rational maps. `Projective.Window.eqn` is the polynomial
  monomial identity for the divisor including the hyperplane at infinity.
- `compact_cover` also works on a compact set for a function given
  locally by nonsingular implicit polynomial equations, provided its
  germ is nonzero at each point.

The proof follows a convergent ultrafilter through each coordinate
change. It resolves the base coefficients and their weighted
differences, ramifies to clear denominators, and blows up coordinate
pairs. The induction decreases the dimension, the vertical jet order
or the sum of the scaling exponents. A finite-cover argument gives
the compact lists. The projection and unit are then expressed as
polynomial outputs of a common nonsingular implicit system.

**Orders in terms of the input**

`order_verified : OrderClaims` additionally proves that the orders admit
a primitive-recursive bound in the dimension and total degree.
`uniform_order` and `Projective.atlas_bound` bound the entire sum of
the exponents. The projective variant marks infinity using one extra
degree. `Bounds.bound_pr` proves primitive recursiveness.

The proof uses one polynomial descent per dimension. Multiplication
on reduced monomials gives an annihilating polynomial for each test
on a tuple of roots. The lowest nonzero coefficient controls every
nonzero implicit branch of that test. The tests include all centered
cluster coefficients and their weighted differences. Their required
degree is bounded in `Probe.descend`. On a resolved base, implicit
factorization at coprime products and division by common monomials
produce all the roots, with multiplicity, after a bounded power
substitution. The same descent bounds the order of every nonzero root
difference. This bounds the depth of the final blowup tree.

**Quantitative chart lists**

`cost_verified : CostClaims` combines the affine and projective results
with primitive-recursive bounds in the input dimension and degree.
`effective_lifting` bounds the number of charts in a single global
list. For each compact target, `effective_compact` needs at most that
many compact pieces. `Projective.effective_atlas` covers the entire
principal open. The bounds apply to ambient dimension, monomial order,
total degrees and coefficient one-norms of the implicit equations,
projection and unit. `Projective.Window.map_size` gives the same bound
for the rational map's numerator and denominator.

The main step is `Circuit.lift_estimate`. The coefficients come from
one finite set chosen before any target or branch. Unmarked coordinates
retain their original locations during ramification. Dividing along a
marked coordinate uses a polynomial system for a divided difference.
One implicit reciprocal variable permits normalized coefficients even
for arbitrarily large input constants. Bounded expressions over this
finite set give finitely many polynomial systems. For each system and
exponent vector the chart domain is the interior of the full validity
test. This joins all local patches with identical data.

The charts use complex coefficients and Euclidean open subsets of
affine zero loci. These are existence theorems with primitive-recursive
numerical bounds. They give neither an algorithm producing rational
principal opens nor bounds on reciprocal values on the compact sources.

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

**Why the height is fixed**

Projecting tests on all subclusters, as in
[PeriodAlteration](#periodalteration), gives a bound
exponential in the input degree at each projection. In `PeriodGaps`,
one polynomial of degree `d^2` in an auxiliary variable vanishes at
every difference of two roots of a degree-`d` monic polynomial.
The total degree of the coefficient comparisons on the base is then
bounded by a polynomial in `d` and the input degree.

- `Projection` constructs this equation, records its nonzero
  coefficients and compares weighted coefficient ratios.
- `Comparison` finds two terms of comparable size in the equation.
  After a common ramification, each nonzero difference of bounded roots
  is comparable to a monomial in a finite totally ordered family.
- `Dominant` selects the least exponent occurring arbitrarily close to
  the center. Bounds away from the coordinate hyperplanes suffice to
  divide a regular function by its monomial there and across the axes.
- `Center` uses the diameter of the unordered roots to bound the
  centered coefficients. At least one coefficient remains nonzero at
  the center after scaling, because some gap has the stated lower bound.
- `Branches` splits the resulting coprime factors recursively. A
  single initial ramification suffices. No separability hypothesis is
  required, and coincident roots are retained.
- `Atlas` applies the existing blow-ups, finite arithmetic templates
  and compact lifting to this construction. `Cost` bounds iterations
  of polynomial growth before comparing them with the hierarchy.

The charts have complex coefficients. This construction bounds their
sizes and proves their existence. It does not compute the coefficients
or rationalize them.

</details>

<a name="periodgauges"></a>

<details>
<summary>Effective logarithmic gauges · <code>PeriodGauges</code></summary>

[Lean source](../PeriodGauges.lean) · [Supporting files](../PeriodGauges/)

Import `PeriodGauges`. All names below are in `SharpPeriods`.

**Results**

- `Hermann.kernel` bounds the number and degrees of generators of a polynomial kernel over the complex numbers.
- `AlgebraicChart.Affine.Disc.localGen` and `bounded_solution` give the corresponding homogeneous and inhomogeneous results in the rational local ring at a smooth point of a chart.
- `AlgebraicChart.Affine.Disc.ActionGen.regularGauge` constructs a bounded rectangular gauge for an action whose standard differential lattice has stable reflexive hull.
- `Alteration.Projective.Window.local_bounded` produces such a gauge on a ball around any point of a bounded projective window for a flat rational system with a nilpotent arithmetic model. `Window.shaped` also gives local dominance, the circle criterion and a disc centered at the given point.
- `Packing.projective_of_nil` gives a bounded collection of polynomial charts with a uniform neighborhood scale on the whole principal open when this is the base of the system.
- `Hermann.model_within` shows that the local bound costs at most 30 further iterations of the manuscript's level-zero function. The input bounds the chart size, system rank and polynomial degrees. `Hermann.window_pr` also gives primitive recursiveness for the version using the projective atlas bound.

The local estimates control the width of the gauge and the degrees of the numerators and denominators of every entry. They leave the sizes of the complex coefficients and the minimum neighborhood scale to the subsequent packing and elimination arguments.

**Construction**

`Projector` completes a maximal set of independent equations by standard rows. Columns of its adjugate project onto the kernel after clearing a determinant. Their degrees are at most the input degree times the number of unknowns. `Reassemble` changes one variable, divides by a monic pivot and reduces the residual system to one fewer variable. `Hermann` bounds the resulting recursion.

`AuxiliaryIdeal` proves that the ideal of the local smooth germ is generated by the auxiliary equations. It uses tangent derivations, the grading by the parameter ideal and Krull intersection. `LocalSolve` lifts kernel equations to the ambient polynomial ring and recovers bounded local solutions.

`LogNumerator` presents the dual and the double dual by polynomial kernels. `Words` applies this construction to covariant derivatives through length rank minus one. `GaugeRate` solves for bounded coefficients regular at the center. `BallModel` realizes all field identities simultaneously on a ball.

`ActionRate` homogenizes the principal system and bounds a common denominator supported on the marked divisor. `WindowBound` combines the result with [`PeriodKatz`](boundary.md#periodkatz) and the projective packing interface. `Credit` bounds the integers by a fixed number of elementary operations.

</details>

<a name="periodpacking"></a>

<details>
<summary>Selecting period charts at a common scale · <code>PeriodPacking</code></summary>

[Lean source](../PeriodPacking.lean) · [Supporting files](../PeriodPacking/)

Import `PeriodPacking` for the closed specification
`SharpPeriods.Packing.verified : Claims`.

- `Raw` fixes the polynomial equations and rational projection of each
  label. The local logarithmic model can vary over that label. The
  estimates use individual coefficients, point evaluations and
  reciprocal bounds on the lifted closed polydisc of radius 16.
- `Compact` proves that a compact lifting set covered by local windows
  admits a common bound on all these data and a common neighborhood
  radius. The auxiliary predicate on a window is preserved.
- `Projective` applies compactness to the projective alteration of an
  arbitrary nonzero complex polynomial. The local model hypothesis
  specifies ball domains, dominance on every neighborhood, a width
  bound and degree bounds. The conclusion covers the whole ordinary
  base, including unbounded regions.
- `Profile` bounds the selector and logarithmic presentation on each
  disc. `Table` uses a finite mesh in each bounded source and packs
  the selected windows into a family of compact parts. Both the local
  profile and the bound for the family are monotone and primitive
  recursive in the supplied integer scale.

Compactness gives existence of a common scale. For the weighted
volume systems, the [logarithmic models](#periodgauges)
and [`Witness.scale_verified`](../PeriodWitness/Theorem.lean)
supply the numerical bound needed by `family`.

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

[Transport](../PeriodContinuation/Paths.lean) allows every path from a point to start at
the same chosen vector there. Only the output at the other end has
to agree with the specified branch. The full vector can change
after a loop. On each connected piece of a semialgebraic cut,
[paths](../PeriodContinuation/Components.lean) exist and a [constant vector](../PeriodContinuation/Constants.lean)
in the local frame produces the desired outputs. The proof also
allows a [definable readout](../PeriodContinuation/Readout.lean), auxiliary coordinates
and a [finite cover](../PeriodContinuation/Cover.lean). The resulting
[language](../PeriodContinuation/Language.lean) may be adjoined to the realized periods
without changing the simultaneous graph estimates.

</details>

<a name="periodpoint"></a>

<details>
<summary>The function field of an implicit chart · <code>PeriodPoint</code></summary>

[Lean source](../PeriodPoint.lean) · [Supporting files](../PeriodPoint/)

`SharpPeriods.Point.verified : Claims` constructs the finite field of the chart, its parameter derivatives and admissibility of transported graphs for several intrinsic classes of rational equations.

- `Component` uses the identity principle in implicit coordinate discs. The vanishing ideal of a connected complex chart is prime. A disconnected chart can instead be given a prime containing the implicit equations whose relations vanish on the whole chart.
- `Field` and `Quotient` construct the fraction field of the coordinate ring. The local inverse ensures that the parameter functions are algebraically independent. The invertible Jacobian kills relative derivations. Kähler differentials then vanish, and the field is finite over the parameter field.
- `Calculus` constructs the unique commuting extensions of ordinary differentiation by a lift to the dual numbers.
- `Matrix` reflects identities from analytic points to the generic field and proves equivalence of analytic and algebraic flatness.
- `Reduction` accepts absolute lifts of independent relative cocycles with prescribed differential reductions modulo relative coboundaries. It proves that these are equivalent to a horizontal basis of a subspace of cohomology. Such reductions exist for every basis of the full connecting module.
- `Theorem` constructs a nonempty principal-open regular rational equation for every differential subquotient of a projective connecting module. A supplied equation already regular on the entire chart gives definability on arbitrary semialgebraic branch restrictions in that chart.

**Applying the criterion**

For a connected implicit patch use `T := connected A h`. A rational system `P : Equation A r` with `P.Reduces T` gives `General.Admissible A P.localMatrix` from semialgebraicity of the patch alone. Alternatively use `P.Arithmetic T` or `P.Projective T` for its standard-frame connection. None requires the user to choose a field extension, generic point or extension of a parameter derivation.

The graph result applies to the horizontal germ and pairing hypotheses of [`PeriodGeneral`](#periodgeneral). The existence of a generically regular equation makes no claim about extension of that particular frame through its own poles.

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

The exceptional set may contain the entire parameter domain.
The proof uses two triangulations and never requires a single
horizontal vector on the whole domain.

1. An [implicit analytic window](../PeriodEtale/Window.lean) reduces the system to
   a flat equation on an ordinary ball. [Local uniqueness](../PeriodEtale/Unique.lean)
   gives the [covering space](../PeriodEtale/Covering.lean) of germs and
   [homotopy lifting](../PeriodEtale/Homotopy.lean) transports a prescribed value.
2. [Triangulation](../PeriodEtale/Hardt.lean) labels the principal locus. Each
   smaller face lies in the closure of a larger face from that locus.
   Their union has a [contraction](../PeriodEtale/Contract.lean) fixing any specified
   starting point of the smaller face.
3. A [duplicated incidence](../PeriodEtale/Principal.lean) makes the full horizontal
   vector a permitted readout on the larger face. [Relative closure](../PeriodEtale/Extend.lean)
   gives its graph on the smaller face.
4. Triangulate the intersection with the actual cut.
   [Transport uniqueness](../PeriodEtale/Transport.lean) identifies the prescribed
   scalar values on each piece. [Projection](../PeriodEtale/Evaluate.lean) removes
   the chart coordinates.

The more general `Etale.across` only needs a semialgebraic pair
with the indicated relative density. These are definability
results. The proof assigns no quantitative costs to the implicit
windows or to a choice of principal open.

</details>

<a name="periodbundle"></a>

<details>
<summary>Definability from local logarithmic extensions · <code>PeriodBundle</code></summary>

[Lean source](../PeriodBundle.lean) · [Supporting files](../PeriodBundle/)

`SharpPeriods.Bundle.verified` collects the compactness, local monodromy, covering and graph conclusions. The graph has the real and imaginary parts of every component, with the branch domain included in the parameter relation.

* `Atlas.Regular.graph` uses algebraic frames on a locally embedded base, an algebraic pairing, and a projective compactification with local logarithmic gauges. Its `Stratum.Single` hypothesis fixes an initial class at each starting point and asks only for agreement of the transported pairings at the endpoints of paths. `Atlas.Regular.flat_graph` takes a single flat section.
* `Flat.pull` verifies flatness and pulls back horizontal germs on a stratum of any codimension. `implicit` uses a principal open and a nonsingular parameter Jacobian. `LogGauge.frame` contracts a logarithmic one-form against the induced tangent fields. `Frame.extension` computes the inverse change of frame. Rational residue exponents give quasi-unipotent monodromy. Real exponents suffice for definability.
* `Projective.compact`, `EtaleAt.lifts` and `etale_cover` produce finitely many discs from pointwise charts. `Patch.coefficients` and `Patch.budget` give the local differential chain and semialgebraic incidence. `Patch.continued` implements path lifting and rational recovery before `Covered.definable` projects the auxiliary variables.
* `Stratum.Period.definable` also accepts rectangular presentations, transverse spectral tests and arbitrary readouts definable in the analytic language.

The compactification criterion takes the local algebraic logarithmic extensions and the residue or monodromy condition as input. It does not construct these for every abstract Gauss–Manin connection. No disc sizes, analytic bounds or finite atlas are required from the caller.

</details>

<a name="periodgeneral"></a>

<details>
<summary>Period graphs in intermediate languages · <code>PeriodGeneral</code></summary>

[Lean source](../PeriodGeneral.lean) · [Supporting files](../PeriodGeneral/)

`SharpPeriods.General.verified : Claims` gives unrestricted graph definability and a single quantitative sharp filtration for intermediate languages.

- `Readout` applies the extension through exceptional faces from [`PeriodEtale`](#periodetale). The actual semialgebraic cut may lie entirely above a zero of the denominator used for restriction of scalars. A transported vector can be read by an arbitrary definable relation.
- `System` takes a finite algebraic atlas of a stratum. Frames, ranks and chart dimensions can vary. Pairings are rational in each frame. The vector comes from a local horizontal section or is transported along every path from a common initial value. Only the scalar or tuple read from it has to be path independent. A logarithmic cover from [`PeriodBundle`](#periodbundle) gives a second sufficient criterion. `Presented.definable` combines finitely many strata.
- `Theorem` places branch graphs in the analytic language and includes the projective period generators from [`PeriodRealized`](#periodrealized). `intermediate` and `selected` give all of `Realized.Conclusion` for every intermediate language and every chosen collection of the additional graphs.

**Scope**

Arithmetic regularity can come from `Descent.Intrinsic`, `Gauss.Geometric`, `Cartan.Geometric` or `Spread.Geometric`. The last input describes a subquotient of the connecting map on an algebraic smooth diagram with finite coherent cohomology. A relation between a given transported state and these differential equations must still be supplied. The criterion does not assume a bound on the singularities or a cost for the supplementary Gauss–Manin graphs. The numerical estimates of `Realized.Conclusion` concern its three bounded presentations and real integrals. The two inclusions for larger languages are ordinary definability.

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

* [Coframes](../PeriodSmoothProjective/Coframes.lean) turns a standard smooth presentation into
  local coordinates with an invertible completed Jacobian. The forms
  are ordinary, with no logarithmic boundary.
* [Cover](../PeriodSmoothProjective/Cover.lean) first finds standard smooth principal opens on
  each original coordinate chart. Homogenization to a common degree
  and multiplication by each original coordinate give a new list of
  homogeneous polynomials with no common zero.
* [Localize](../PeriodSmoothProjective/Localize.lean) and [Intersections](../PeriodSmoothProjective/Intersections.lean)
  identify the new ratio rings as localizations and prove standard
  smoothness on every intersection. These arguments allow zero
  divisors in the graded algebra.
* [Scheme](../PeriodSmoothProjective/Scheme.lean), [Graded](../PeriodSmoothProjective/Graded.lean) and
  [Geometry](../PeriodSmoothProjective/Geometry.lean) construct the affine open cover of the
  original scheme. They prove agreement of the homogeneous
  localizations, structure maps, overlap maps and intersection opens.
  The original degree-one generators need no coframe or specified
  Jacobian minors.

In characteristic zero the resulting Čech–de Rham cohomology is
finite dimensional. The Gauss–Manin connection and every differential
subquotient have projective origin. Over a finite extension of the
rational function field with the extending derivations,
[`arithmetic`](../PeriodSmoothProjective/Connection.lean) proves the arithmetic criterion in
any basis. On a connected implicit patch, `equation` gives a frame
and a regular matrix on a nonempty principal open. For an equation
already regular on the whole patch, `periods` takes a generic cocycle
reduction and proves the graph theorem on every semialgebraic cut.

This identifies the scheme and its algebraic differential system.
Comparison with the direct image for a general singular pair requires
a further theorem.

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

* [Overlaps](../PeriodProj/Overlaps.lean) constructs the localization hypotheses for
  chart intersections. The standard polynomial chart maps onto each
  chart even when the coordinate ring has zero divisors.
* [Standard](../PeriodProj/Standard.lean) and [Naturality](../PeriodProj/Naturality.lean) identify
  these charts with Mathlib's homogeneous localizations for a graded
  algebra generated in degree one. The ring isomorphisms commute with
  Mathlib's restriction maps.
* [Finiteness](../PeriodProj/Finiteness.lean) proves `projective_forms` for every
  exterior degree of relative Kähler differentials. It also proves
  `projective_modules` for chartwise finite modules with compatible
  localization maps. The coordinate set is finite and the base ring
  Noetherian.

The conclusion is finite generation of Čech cohomology over the base,
expressed in terms of representatives modulo boundaries. No smoothness
or choice of graded presentation of the sheaf is required. This proves
a finiteness input for projective Gauss–Manin calculations. Comparing
these calculations with a direct image of mixed Hodge modules requires
additional arguments.

</details>

<a name="periodsheaves"></a>

<details>
<summary>Coherent modules in projective coordinates · <code>PeriodSheaves</code></summary>

[Lean source](../PeriodSheaves.lean) · [Supporting files](../PeriodSheaves/)

`SharpPeriods.Sheaves.verified : Claims` proves finiteness of all Čech cohomology classes over a Noetherian coefficient ring for normalized affine coordinate charts.

- `Extension` extends an individual section on an intersection after multiplication by a power of the homogeneous coordinate product. The proof also clears torsion when two sections agree after restriction.
- `Grading` uses locally finite generators to make finitely many homogeneous global sections. Their polynomial combinations give a graded presentation in the sense of [`PeriodCoherent`](#periodcoherent).
- `Localize` identifies each localized degree-zero piece with the original affine module. The identifications commute with restrictions and induce a linear equivalence of Čech complexes.
- `Modules` uses ratios of homogeneous coordinates to act on the chart modules. `Space.Quotient` says the normalized coordinate functions generate the chart rings after inverting the indicated product. `Space.Modules` imposes the usual lifting and kernel conditions for localization.
- `Theorem` invokes graded projective finiteness and yields `Space.Modules.finite`. The chart modules need only be finite over their own rings. The proof chooses the global homogeneous presentation.

The index set consists of nonempty subsets of the ordered homogeneous coordinates. The conclusion concerns the quotient of Čech cocycles by coboundaries for this cover. It includes rings with zero divisors. No comparison to topological cohomology is used.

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

For a nonempty set $S$ of coordinates, the module on the
intersection is made of fractions with denominator
$(\prod_{i\in S} X_i)^k$ and numerator of degree $c+k|S|$.
The complex uses the ordered [Čech incidence matrix](../PeriodKoszul/Index.lean).
Its cohomology is the image of the kernel in the quotient by the
range. All Čech degrees are included.

* [Sections](../PeriodCoherent/Sections.lean) and [Rows](../PeriodCoherent/Rows.lean) keep the degree
  when clearing denominators and killing localization torsion.
* [Elimination](../PeriodCoherent/Elimination.lean) and [Normal](../PeriodCoherent/Normal.lean) use
  monomial division to remove exact terms from a free cocycle.
  The remainder vanishes outside the full intersection, and every
  Laurent exponent there is negative. For generator degrees $d_j$,
  any $t\ge\max(0,\max_j(d_j-c))$ suffices as a common denominator
  exponent in [Free](../PeriodCoherent/Free.lean).
* [Syzygies](../PeriodCoherent/Syzygies.lean) proves finite homogeneous generation
  of the relations. [Presentation](../PeriodCoherent/Presentation.lean) preserves
  the presentation on each intersection. [Shifting](../PeriodCoherent/Shifting.lean)
  reduces the finiteness assertion to free twists in finitely many
  steps. It requires no finite free resolution of the module.
* [Augmentation](../PeriodCoherent/Augmentation.lean) shows that removing the
  augmentation adds at most the image of a single finite piece.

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

* [Products](../PeriodProjectivePair/Products.lean) and [Choice](../PeriodProjectivePair/Choice.lean) choose the
  common opens. This uses the unit ideal on the ambient polynomial
  chart. An element in the kernel of a quotient gives the empty
  principal open there. Products refine good opens, so even an
  entire component in a kernel is allowed.
* [ChartMaps](../PeriodProjectivePair/ChartMaps.lean), [Graded](../PeriodProjectivePair/Graded.lean) and
  [Scheme](../PeriodProjectivePair/Scheme.lean) prove the agreement of coordinate pullbacks
  with Mathlib's contravariant maps of projective schemes. The
  inverse image of each intersection is the same intersection on
  the other member. Arbitrary rings with zero divisors are allowed.
* [Family](../PeriodProjectivePair/Family.lean) constructs compatible diagrams from
  coordinate-preserving algebra maps. For a two-term diagram this
  gives the relative complex of the pair. [Intrinsic](../PeriodProjectivePair/Intrinsic.lean)
  identifies the connection on ordinary Kähler forms with the canonical
  connecting operator and proves mixed geometric origin.
  On an algebraic patch, `Common.principal` constructs a regular
  equation on a nonempty principal open. `Common.unrestricted`
  accepts a specified equation and a reduction of ordinary relative
  cocycles at the generic point and gives the graph theorem throughout
  the original patch.

The origin assertion concerns the constructed differential module.
A family given by a general mixed Hodge module still needs a
comparison with this system.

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

The namespace is `SharpPeriods.SmoothProj.Closed`.

* [Pullback](../PeriodClosedProjective/Pullback.lean) presents the inverse image of an affine
  open by a quotient ring. Localization is stable under the resulting
  categorical pullback. [Atlas](../PeriodClosedProjective/Atlas.lean) descends normalized
  coordinates and compatible restrictions to the quotient charts.
* [Choose](../PeriodClosedProjective/Choose.lean) chooses projective coordinates that work
  on all the members at once. [ChartChange](../PeriodClosedProjective/ChartChange.lean)
  identifies the map from each new chart to its original chart.
  [Smooth](../PeriodClosedProjective/Smooth.lean) proves that every intersection on every
  member is standard smooth. `affineCover` covers the original
  member, and `intersections` identifies the intersection opens.
* [Diagram](../PeriodClosedProjective/Diagram.lean) proves that the diagram uses the original
  scheme maps. The connection on its ordinary Čech–de Rham
  cohomology has mixed geometric origin.
* [Equation](../PeriodClosedProjective/Equation.lean) gives the canonical connecting rule.
  On a connected implicit patch, `principal` gives a regular
  equation for any differential subquotient on a nonempty principal
  open. If an equation is already regular across the whole patch,
  `unrestricted` tests it on relative cocycles at the generic
  point. The graph conclusion then holds on arbitrary semialgebraic
  cuts, including ones inside the exceptional locus of another frame.

The construction uses smooth members and compatible embeddings
into a single scheme. Resolving a general singular pair and
comparing the resulting system with a mixed Hodge module are
separate problems.

</details>

<a name="periodreducible"></a>

<details>
<summary>Singular projective pairs with smooth intersection representatives · <code>PeriodReducible</code></summary>

[Lean source](../PeriodReducible.lean) · [Supporting files](../PeriodReducible/)

Import `PeriodReducible`. The namespace is `SharpPeriods.Reducible`.

Take two closed subschemes of a smooth projective scheme over a
field of characteristic zero containing ℂ. The morphism of the pair
commutes with their embeddings. Give the ambient projective scheme
by a graded ring generated by finitely many elements of degree one.
The ground field has a system of differential coordinates.

[`Independent.geometric`](../PeriodReducible/Independent.lean) proves geometric
origin of the intrinsic completed relative de Rham connection
through degree `d`. Each of the two supports is the union of a
nonempty finite list of closed sets. Within **each** list, the
intersection of any one to `d+1` sets must be the image of
a smooth closed subscheme in the same ambient scheme. Empty
intersections are allowed. There is no transversality condition,
no test on cross intersections and no reducedness condition.
For example, a smooth projective scheme with a marking that is
a union of smooth divisors with smooth intersections qualifies.

Here geometric origin means membership in
[`Mixed.Origin`](boundary.md#periodmixed), the class of
differential modules generated from the projective systems by
subquotients and exact sequences. Over the function field of a
connected semialgebraic implicit patch this gives finite rank,
arithmetic nilpotence and a regular equation on a nonempty
principal open. A regular equation on the original patch
carried by independent intrinsic classes satisfies the
horizontal graph theorem there.

The [arbitrary-cover theorem](#periodgenericcover)
also lowers the required degree on the marking by one and
allows pairwise intersections that are unions of smooth supports.

**Proof**

* [`Member.scheme_map`](../PeriodReducible/ClosedSupports.lean) identifies the
  arrows in the constructed diagram with actual restrictions
  of scheme maps. The common affine cover is adapted to
  finitely many smooth representatives. The ambient rings
  and their quotients give equivalent intrinsic systems.
* [`same`](../PeriodReducible/Locus.lean) uses equality of radicals to transfer
  geometric origin between closed supports, through their
  scheme-theoretic intersection.
* [`finite`](../PeriodReducible/Theorem.lean) uses the horizontal Mayer–Vietoris
  sequence. In degree `k` only a `j`-fold intersection in
  degree `k+1-j` is needed, for `1 ≤ j ≤ k+1`. At degree
  zero the restriction map is injective.
* [`geometric`](../PeriodReducible/Theorem.lean) uses a single decomposition by
  smooth pairs in every degree. [`principal` and
  `unrestricted`](../PeriodReducible/Equation.lean) give its differential equation
  and branch results.
* [`Independent.conclusion`](../PeriodReducible/Independent.lean) treats the
  two lists separately. Write the pair as the union of
  `(Y, ∅)` and `(Z, Z)` on closed supports. The intersection
  is `(Z, ∅)`. The degree restriction applies separately to
  each list.

The proof does not construct such decompositions for arbitrary
singularities or identify the resulting cohomology with the
direct image of a mixed Hodge module.

</details>

<a name="periodproper"></a>

<details>
<summary>Arithmetic of smooth projective connecting maps · <code>PeriodProper</code></summary>

[Lean source](../PeriodProper.lean) · [Supporting files](../PeriodProper/)

`SharpPeriods.Proper.verified : Claims` gives finite dimension, arithmetic nilpotence in suitable integral models, and unrestricted graph definability for a smooth projective diagram. The arithmetic result holds for differential subquotients and every chosen basis.

- `Charts` descends ordinary coordinate rings and their principal-open localizations to every subring of the ground field containing a fixed finite set.
- `Forms` proves that alternation and localization commute. The proof clears torsion even if a chart restriction has a kernel.
- `Comparison` identifies the Čech complexes of integral relative forms with the localized modules of [`PeriodSheaves`](#periodsheaves).
- `Reverse` extends derivatives through localizations by using the dual numbers. The proof constructs the inverse relative transition matrix.
- `Atlas` uses standard smooth presentations on the ordered projective opens and their nonempty intersections. `Boundary.family` builds a diagram using the given chart restrictions. For ordinary differential forms `no_boundary` proves the compatibility. For logarithmic forms the marked parameters must pull back in both directions to products of marked parameters and units, with the indicated parameters regular.
- `Theorem` proves `Atlas.coherent` over the supporting rings and `Atlas.finite` for the entire connecting module in characteristic zero. `Origin.frame` produces a finite basis with arithmetic nilpotence. `Geometric.admissible` gives the chart criterion of [`PeriodGeneral`](#periodgeneral).

**Scope**

The input over the function field is an algebraic diagram. The projective rings come with normalized coordinate ratios, generation after inverting their product, and localization on intersections. Each affine ring has a presentation with an invertible Jacobian in the sense of `Spread.Smooth`. Neither coherent finiteness nor an integral spread is required as input. Identifying a transported section with a horizontal germ for the resulting connection is a separate comparison question. The proof does not assert existence of a smooth projective compactification or a normal crossing boundary for every algebraic family.

</details>

<a name="periodfiltered"></a>

<details>
<summary>Finite projective diagrams · <code>PeriodFiltered</code></summary>

[Lean source](../PeriodFiltered.lean) · [Supporting files](../PeriodFiltered/)

The declarations are in `SharpPeriods.Filtered`. Import `PeriodFiltered`
for `verified` and its closed statement `Claims`.

* `Levels.origin` and `Blocks.origin` pass from geometric connecting
  modules of separate columns to the connecting module of a filtered
  complex. A relation on cohomology keeps track
  of representatives with zero preceding columns. If the leading
  class vanishes, subtracting a lifted coboundary advances the
  filtration. The relation is horizontal for the connecting maps.
* `Projective.origin` applies this argument to a triangular diagram
  of ordinary or logarithmic projective charts. `Components.origin`
  constructs the family and checks its incidence identities for a
  signed product of index systems. `sorted` supplies an ordering
  when the layers are given in an arbitrary order.
* `Embedded.origin` needs only chart maps preserving the projective
  coordinate ratios in the ordinary smooth case. `SmoothPair.origin`
  specializes to a single arrow. `SmoothPair.pull_eq` identifies the
  actual restriction. `coneEquiv`, `alternates` and `total` identify
  this complex with the shifted mapping cone by a degree sign.
* `sections` and `admissible` apply to independent horizontal
  sections of a projective diagram. `verified.sections` gives
  analytic-language graphs on unrestricted semialgebraic cuts.

The projective layers and their incidences are input. This development
does not resolve a singular pair or identify its cohomology with
that of a given diagram. The de Rham differential and connecting maps
are the explicit coframe operators of [`PeriodCartan`](#periodcartan).

</details>

<a name="periodgenericcover"></a>

<details>
<summary>Geometric origin on any affine cover of a projective pair · <code>PeriodGenericCover</code></summary>

[Lean source](../PeriodGenericCover.lean) · [Supporting files](../PeriodGenericCover/)

Import `PeriodGenericCover`. The namespace is
`SharpPeriods.GenericCover`.

[`verified`](../PeriodGenericCover.lean) proves the closed
proposition `Claims`. Start with the function field of an
implicit semialgebraic complex patch. Embed the two members
of a closed pair in a smooth projective scheme over that
field, presented by a graded algebra generated in degree one.
Use any finite affine cover of the first member and the induced
cover of the marking. The input may present the coordinate
rings of the intersections by quotients of finite-type algebras.

**Hypotheses in degree $k$**

The [support test](../PeriodGenericCover/Degree.lean) in degree $j$ has two alternatives.

1. Give a finite nonempty list of closed pieces covering the
   support. Every intersection of one to $j+1$ pieces is the
   image of some smooth closed subscheme. An empty image is
   allowed. The scheme structures need not coincide.
2. The support is a finite union of members of an
   [arrangement](../PeriodGenericCover/Arrangement.lean). Its members are images
   of smooth closed subschemes. Each pairwise intersection
   is a finite union of members of the arrangement. The
   intersection can itself be singular.

Apply the test to the first member in degree $k$ and, only
if $k\gt 0$, to the marking in degree $k-1$. The two tests are
independent. There are no cross-intersection or transversality
conditions. [In degree zero](../PeriodGenericCover/LowDegree.lean) any marking is allowed. For instance,
in degree one a smooth projective first member can be marked by
**any finite union of smooth closed supports**, even with singular
intersections. Both members may have extra nilpotent structure.

[`isolated_intersections`](../PeriodGenericCover/Points.lean) gives an all-degree
criterion using only pairwise intersections. For distinct smooth
supports, it suffices that each intersection be finite with
smooth singleton representatives. For rational points over the
ground field, [`rational`](../PeriodGenericCover/Points.lean) constructs the
representatives. The criterion allows empty intersections.

**Conclusions**

* The intrinsic completed relative de Rham connection has
  [geometric origin](boundary.md#periodmixed). It has finite
  rank. In a basis it gives a flat rational differential
  equation with no poles on a nonempty principal open.
* Suppose independent classes span a differential submodule
  with a pole-free equation on the whole patch. Its
  single-valued horizontal pairings are definable on
  every allowed semialgebraic cut there.
  The cut may be contained in the exceptional locus of the
  auxiliary basis.
* The theorem does not assume an arithmetic certificate, a
  smooth structure on the original closed subschemes, or
  standard smooth coordinates on the input cover. It does not
  prove that every singular algebraic pair passes the tests
  or that every section of an abstract Gauss–Manin bundle has
  a representative in this complex. Identifying specialized
  Betti evaluations with horizontal solutions also requires
  a comparison, as in the [smooth-base result](#periodcovariant).

**Changing covers**

[`intrinsic`](../PeriodGenericCover/Intrinsic.lean) extends the chart opens from the
first member to the ambient scheme and constructs the rings,
immersions and restrictions of the intersection diagram.
[`independent`](../PeriodGenericCover/RelativeOpens.lean) proves that two arbitrary
finite affine covers give horizontally isomorphic intrinsic
modules. The ground field may be a function field. The proof
works for separated members and a locally finite-type ambient
scheme. [`comparison`](../PeriodGenericCover/Independence.lean) alternatively uses
ambient affine opens and an affine diagonal.

Principal-open inverses on the combined cover give affine
descent to each retained subcover. Naturality for the intrinsic
connection makes these equivalences horizontal. In particular
each smooth representative can be checked in its own adapted
projective charts. The [geometric construction](../PeriodGenericCover/Theorem.lean)
transports the result to the given cover.

The [diagonal pair](../PeriodGenericCover/Diagonal.lean) has zero intrinsic cohomology
in every degree, by comparison with an acyclic repeated diagram.
This explains why only the preceding degree of the marking is
needed. The proof uses the
[Mayer–Vietoris argument for closed supports](#periodreducible).

</details>

## Arithmetic of Gauss–Manin equations

Trace [nilpotence in integral models](#periodspread) from relative de Rham cochains through diagrams and subquotients. The [curve test](#periodintegraltraits) connects this arithmetic input to regularity. The Frobenius argument supplies rationality without a denominator estimate.

<a name="periodgauss"></a>

<details>
<summary>Arithmetic of relative de Rham cochains · <code>PeriodGauss</code></summary>

[Lean source](../PeriodGauss.lean) · [Supporting files](../PeriodGauss/)

`SharpPeriods.Gauss.verified` collects results on coordinate lifts, global nilpotence and analytic definability above a principal open.

* `Coordinates.Smooth.lift` constructs commuting lifts directly in a standard smooth polynomial presentation. In any of the integral étale coordinate rings covered by `Coordinates.Ordinary`, an ordinary coordinate derivative iterated a prime number of times is divisible by that prime. This follows from the product rule modulo the prime and the invertible parameter Jacobian.
* `Charts.ordinary_divisible` lifts the calculation to cochains. Local derivatives act diagonally on the coefficients of forms. The corrections from lower Čech degrees can be arbitrary additive operators. The number of levels bounds the nilpotence index.
* `Splitting.Complex.connecting` constructs the Gauss–Manin action on cocycles modulo coboundaries from the first two base degrees of the absolute differential. Its square gives the cochain and commutator identities, including the homotopy term.
* `finite_total_image` deduces finite generation from the Čech cohomology groups of fixed form degree. `Lift.Divisible.arithmetic` uses the integral image in characteristic-zero cohomology, so it needs no cohomological comparison with the special fibers.
* `Subquotient.arithmetic` and `change_basis` permit arbitrary horizontal subquotients and changes of basis. `Origin.arithmetic` and `Geometric.intrinsic` give the input to the restriction-of-scalars and regularity theorems in [`PeriodDescent`](#perioddescent).

The cochain criterion requires an integral model whose cocycle classes span and have finitely generated image, together with the first-order triangular action in local coordinates. It does not assume good reduction of a cohomology basis, global nilpotence, regular singularities, exponents, monodromy or analytic growth estimates. Construction of such a model from arbitrary geometric families is a separate question.

</details>

<a name="periodcartan"></a>

<details>
<summary>Gauss–Manin cohomology on finite algebraic diagrams · <code>PeriodCartan</code></summary>

[Lean source](../PeriodCartan.lean) · [Supporting files](../PeriodCartan/)

`SharpPeriods.Cartan.verified : Claims` gives arithmetic nilpotence for differential subquotients of the relative de Rham cohomology described here. Together with restriction of scalars and the Katz argument, it yields graph definability on a principal open of an étale patch.

**Construction**

- `Forms` and `Pullback` use the values of a form on words in a local tangent frame. They prove the exterior product rule, the square-zero identity and the chain rule for a varying closed coframe. In characteristic zero, skew symmetry forces repeated-index coefficients to vanish.
- `Diagram` implements the signed cochain differential on comparable patches. `Separated` and `Curvature` compute its first three components in base degree, with both contractions from changing the horizontal lifts.
- `Connection` identifies the induced map on relative cohomology with the connecting map, independently of the absolute lift. Curvature is an explicit coboundary on relative cocycles.
- `Integral`, `Degrees` and `Coherent` use two filtrations. In Čech degree the diagonal differentiates ordinary coefficients. In relative form degree the diagonal is the signed Čech differential. Finite generation of its cohomology implies finite generation of the image of integral classes in field cohomology.
- `Theorem` descends prime divisibility to differential subquotients. Each class may be spread out over its own finitely generated ring. A single integral model whose classes span also gives the separate `Gauss.Origin` criterion when the charts have ordinary horizontal lifts.

**Hypotheses**

`Data.Absolute` specifies commuting local derivatives, scalar-compatible pullbacks, closed transition coframes and base lifts. `Data.Absolute.Spread` requires integral models with finite coherent cohomology and a derivative test on each patch. `horizontal_of_coordinates` verifies the test using étale coordinates. There is no assumption on singularities, residues, monodromy or primes in the graph criterion. This module works with an explicit algebraic diagram. A comparison to a scheme or a topological cycle representative is a separate input when needed.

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

`SharpPeriods.Spread.verified : Claims` supplies commuting derivatives on the geometric base, arithmetic nilpotence of de Rham subquotients and the principal-open graph theorem. It removes the ring-of-definition, lift, transition coframe, curvature and prime-divisibility hypotheses from the explicit cochain construction.

- `Base` includes any finite set of algebraic functions in a finitely generated differential ring. A finite separability test on a basis ensures that residual derivations are determined by the ordinary coordinates.
- `Coordinates` and `Diagram` spread out a polynomial chart, its Jacobian inverse, all transitions and any chosen cocycle. Alternation makes the coefficient support finite.
- `Lifts` differentiates polynomial coefficients via dual numbers, solves the implicit derivative equations using the inverse Jacobian and descends the derivations to the quotient rings.
- `Transition` proves that algebraic restriction maps induce closed pullbacks and that the pullbacks compose. It allows logarithmic coordinates when boundary functions pull back to monomials in boundary coordinates times units and are nonzero divisors.
- `Theorem` constructs the absolute differential, relative cohomology and connecting map on a finite algebraic diagram. The resulting connection and every differential subquotient satisfy the arithmetic criterion when fixed-degree Čech cohomology is finite.

**Scope**

`Family` uses explicit affine complete intersections. It records the algebraic restriction maps and their composition law. `Family.Coherent` asks for finite generation in each fixed form degree for all sufficiently large supporting rings. The filter `large` means that a single finite set of field elements must be included. The field is a finite extension of a complex rational function field. No hypothesis refers to singularity growth, monodromy or the behavior at a prime. The criterion does not supply identification of the algebraic subquotient with a particular topological period system.

</details>

<a name="perioddescent"></a>

<details>
<summary>Restriction of scalars for arithmetic differential modules · <code>PeriodDescent</code></summary>

[Lean source](../PeriodDescent.lean) · [Supporting files](../PeriodDescent/)

`SharpPeriods.Descent.verified` collects arithmetic descent, realization on an ordinary principal open, and period graph definability on a smooth algebraic stratum above such an open.

* `restrict_arithmetic` transfers global nilpotence along any finite extension of the complex rational function field. A finite integral table controls all coordinates. `detect_separable` uses the simple-root identity for the minimal polynomial to kill the prime derivative of the algebraic basis modulo each prime. No discriminant, integral basis or nilpotence index for the restricted system is input.
* `Realization.nilModel`, `Realization.fuchs` and `Realization.uniform` connect the result to the Katz criterion, projective alterations and analytic cost estimates. The matrix order is the original rank times the degree of the field extension.
* `Generic.derivative` proves specialization of the field derivation in implicit étale coordinates. `Algebraic.rule` proves the intertwining identity for both bases. `Germs.push` constructs local ordinary germs. The large system has a rational recovery map.
* `principal_graphs` chooses both auxiliary frames and the exceptional polynomial. `Intrinsic.open_graph` also proves integrability on the whole original patch. `Single` needs only a common starting class and an endpoint pairing independent of the path. The parameter relation may be any semialgebraic set.

The input is the smooth patch with its generic field, finite over the parameter field, original regular connection entries, and global nilpotence of that original differential module. The principal-open graph conclusion here excludes the zeros of one nonzero polynomial in the étale parameters. No compactification or condition on singularities or monodromy is imposed.

</details>

<a name="periodintegralmodels"></a>

<details>
<summary>Integral models on smooth charts · <code>PeriodIntegralModels</code></summary>

[Lean source](../PeriodIntegralModels.lean) · [Supporting files](../PeriodIntegralModels/)

`SharpPeriods.IntegralModels.verified` proves an algebraic saturation theorem and obtains integral coordinate models on entire affine charts of a smooth complex scheme from `WeylKatz.Bundle.Global`. The arithmetic condition is given on the function fields of the components. A curve can lie inside a proper closed subset, so passing only to the generic points of the charts would leave such curves untreated.

* `Purity` proves that for finitely generated subrings A and B of a commutative ring, for all sufficiently large primes p and all elements x of B, membership of px in A implies membership of x in A. The proof lifts x to a homogeneous term over a Noetherian ring generated by constants from A, an indeterminate, and the generators of B times that indeterminate. Stabilization of integer torsion modulo the indeterminate allows repeated division. The set of exceptional primes is independent of x and the homogeneous degree.
* `Global` uses the same idea to detect divisibility simultaneously in finitely many components and transfers iterated coordinate equations back to one differential ring over the integers.
* `Theorem` applies this construction to the chart matrices. One may prescribe finitely many additional chart functions. The cited nilpotence condition allows the order of iteration to depend on the prime.

The result places no numerical bound on the exceptional primes or the number of iterations. See [`PeriodIntegralTraits`](#periodintegraltraits) for the curve test.

</details>

<a name="periodintegraltraits"></a>

<details>
<summary>The curve test from arithmeticity · <code>PeriodIntegralTraits</code></summary>

[Lean source](../PeriodIntegralTraits.lean) · [Supporting files](../PeriodIntegralTraits/)

`SharpPeriods.IntegralTraits.rational` proves `AlgebraicBundle.Rational F` from `WeylKatz.Bundle.Global F` on a smooth complex scheme. `origin` gives the result for the specified geometric origins. `factor` transfers rationality and definability of frames to a regular-singular connection whose local solutions are a subquotient of those of F. `verified` includes the curve test directly for commuting coordinate equations over an affine complex algebra with a common integral model.

* `Presentation` realizes the valuation ring of an algebraic curve in its fraction field. It uses the residue at the place, a smooth affine neighborhood with the chosen uniformizer as differential coordinate, and the unit Jacobian of its presentation to spread the Euler derivation.
* `Lattice` applies the cyclic equation argument of [`PeriodKatz`](boundary.md#periodkatz) and the splitting theorem for rational residues. It produces scalar Fuchs relations of length at most the rank and then a full logarithmic lattice.
* `Theorem` uses the chain rule for the pullback of the flat system. The integral model from [`PeriodIntegralModels`](#periodintegralmodels) lies in the actual chart ring and can be specialized by an algebra map to a curve field with nonzero kernel. The chosen place need not have a center in the chart. The conclusions therefore include exceptional curves and points at infinity.

The rational-exponent assertion uses algebraic curve places. The transfer of monodromy for more general holomorphic discs under an isomorphism of solution sheaves is a separate result in [`PeriodRationalTransport`](#periodrationaltransport).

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

**Proof**

`Specialize` uses Chevalley's theorem. The image of the complement of
the zero locus contains the generic point, hence a principal open.
`Field` shows that the residual condition survives field operations
and transport in either direction through an embedding. A
transcendental value could survive specialization as a polynomial
variable, which cannot be fixed by Frobenius.

`Twin` specializes two complex embeddings simultaneously, preserving
a chosen nonzero difference. On each image of the ring of integers
a finite set of generators has values in the prime field. The two
kernels are therefore distinct prime ideals of norm `p`.

`Rational` rules out these two ideals at every large prime.
Use one choice over each prime to represent the norms
`N! * k + 1`, avoiding every ideal of the other choice. Multiply
each such ideal by the second choice over a prime `p`. These ideals
distinguish both `p` and `k`. The number field asymptotic for
ideals of bounded norm would bound the sum of the prime reciprocals.
Their divergence forces the simple number field to have degree one.

The proof is qualitative. It gives no numerical denominator bound
for the resulting rational value.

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

[Chart](../PeriodGeometricAffine/Chart.lean) starts on a principal open supporting a smooth affine diagram. [Extend](../PeriodGeometricAffine/Extend.lean) constructs a differential lattice across the complement where the Betti system is locally constant. Sheafifying the lattice and continuing the local comparison recover the full chart.

[Integral](../PeriodGeometricAffine/Integral.lean) handles reducible smooth bases. Derivations preserve minimal primes in reduced rings. The resulting differential module on a component is projective, which gives an integral open chart through each point, including nonclosed ones.

</details>

<a name="periodgeometricglue"></a>

<details>
<summary>Arithmetic realization from local comparisons · <code>PeriodGeometricGlue</code></summary>

[Lean source](../PeriodGeometricGlue.lean) · [Supporting files](../PeriodGeometricGlue/)

`SharpPeriods.GeometricGlue.verified` constructs a finite locally free algebraic connection on the entire smooth complex base of a `GeometricPeriods.Pair`. Its analytic solutions identify with the transported relative cycles. The image has any prescribed cohomological shift, and the connection satisfies `WeylKatz.Bundle.Global`.

The input `Local P` asks for an open algebraic neighborhood at every scheme point, an arithmetic bundle on that neighborhood, and a `Link` identifying its dual fibers with the given cycles and taking local flat families to horizontal sections. These choices can have different affine presentations. Their agreement on overlaps is a conclusion.

1. [Regions](../PeriodGeometricGlue/Regions.lean) restricts both presentations to the same affine base. [Transitions](../PeriodGeometricGlue/Transitions.lean) uses uniqueness of local solutions and the algebraicity theorem for horizontal maps to compare their coefficients.
2. [Coordinates](../PeriodGeometricGlue/Coordinates.lean) separates regular functions by their complex values. [Sheaf](../PeriodGeometricGlue/Sheaf.lean) glues fields of linear functionals on the cycle spaces. [Trivializations](../PeriodGeometricGlue/Trivializations.lean) gives actual finite free trivializations on the localized sites.
3. [Probes](../PeriodGeometricGlue/Probes.lean) represents every vector field at any complex point by a tangent to an analytic probe. [Pairings](../PeriodGeometricGlue/Pairings.lean) computes derivatives in a local frame. [Differentiation](../PeriodGeometricGlue/Differentiation.lean) uses all flat cycles to prove the derivative is independent of the frame. [Connection](../PeriodGeometricGlue/Connection.lean) proves the Leibniz, bracket and restriction identities.
4. [Arithmetic](../PeriodGeometricGlue/Arithmetic.lean) recovers the original free model in each window. [Transport](../PeriodGeometricGlue/Transport.lean) constructs the global dual comparison, and [Theorem](../PeriodGeometricGlue/Theorem.lean) packages the shifted image.

The construction works on the whole base without requiring an irreducibility or quasi-compactness hypothesis. The numerical bounds for specific period integrals are separate from this qualitative descent theorem.

</details>

<a name="periodgeometricglobal"></a>

<details>
<summary>A Gauss–Manin bundle on the prescribed stratum · <code>PeriodGeometricGlobal</code></summary>

[Lean source](../PeriodGeometricGlobal.lean) · [Supporting files](../PeriodGeometricGlobal/)

Start with a complex algebraic pair on a smooth stratum where the relative Betti comparisons are stable. The total space and the marking may be singular. The marking is closed.

[`image P d`](../PeriodGeometricGlobal/Image.lean) constructs an algebraic flat bundle and the shifted analytic de Rham comparison on the **whole** stratum. [Local existence](#periodgeometricaffine) and [gluing](#periodgeometricglue) use the prescribed Betti transport. Global nilpotence proves regularity and rational exponents on curve tests, including places at infinity.

[`verified`](../PeriodGeometricGlobal/Theorem.lean) also compares the construction, uniquely, to every regular realization by an isomorphism of left algebraic differential modules matching the Betti pairings. Compatible base changes uniquely pull back local algebraic sections. The scalar language in [Language](../PeriodGeometricGlobal/Language.lean) is independent of the shift and of all regular choices. [Theorem 1.1](../PeriodTheorem11.lean) uses the [pure-dimensional language](#periodgeometriclanguage) with the shift equal to the dimension of the stratum. The two languages give the same definable sets with real parameters.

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

* `Prime` gives the Frobenius chain rule with an ordinary derivative in the target. It suffices to know vanishing of the prime derivatives of the finitely many transferred coordinates.
* `Transfer` spreads the relation between source and target over one differential ring. The ordinary derivations on a finite extension of a rational function field are controlled on finitely many elements by separability.
* `Generic` specializes a chart at any field-valued point in its domain, in arbitrary algebraic differential coordinates. The generic points of a locally Noetherian scheme belong to every dense open.
* `Theorem` transports a frame across an algebraic isomorphism and uses [`PeriodRationalMorphism`](#periodrationalmorphism) to recover such an isomorphism from the local solutions.

The comparison in this module is an isomorphism over the whole base. The locality statement concerns the chart equations of the specified algebraic connection. The results are qualitative.

</details>

<a name="periodarithmeticpullback"></a>

<details>
<summary>Comparing local systems on a dense open · <code>PeriodArithmeticPullback</code></summary>

[Lean source](../PeriodArithmeticPullback.lean) · [Supporting files](../PeriodArithmeticPullback/)

`SharpPeriods.ArithmeticPullback.verified` takes a dense open immersion of smooth complex schemes, a globally nilpotent algebraic bundle on the source and a regular-singular algebraic bundle on the target. A pointwise isomorphism on the complex duals that preserves local continuation along every continuous path on the source suffices. The target bundle is then globally nilpotent and has rational exponents and definable frames everywhere.

* `BaseChange` proves the chain rule and preservation of arithmeticity, regular singularity and rational exponents under algebra maps of smooth affine bases with specified coframes. These maps need not be dominant.
* `Points` and `Solutions` identify both directions of continuation for the affine presentation of a pulled back bundle. The equations are verified on intrinsic holomorphic probes.
* `Comparison` gives the path criterion `Identifies`. A comparison of Betti cohomology germs by `GermIso`, together with two de Rham comparisons, gives this criterion.
* `Open` refines the source and target algebraic charts along an open immersion. On the image each regular target chart admits an arithmetic realization. `Theorem` combines this with the generic-point test.

This proves transfer even when the comparison is available only on a dense open. It assumes that the target already has a regular-singular algebraic realization.

</details>

<a name="periodaffinearithmetic"></a>

<details>
<summary>Arithmetic comparison on affine charts · <code>PeriodAffineArithmetic</code></summary>

[Lean source](../PeriodAffineArithmetic.lean) · [Supporting files](../PeriodAffineArithmetic/)

`SharpPeriods.AffineArithmetic.verified` tests an algebraic connection on a smooth complex scheme against arithmetic realizations over a cover of a dense open. The target connection is assumed regular singular on the scheme. Each comparison is an isomorphism of the local solutions on the spectrum of a chart ring. The arithmetic realization and the comparison can vary from chart to chart and need no gluing data. The conclusion is global nilpotence, rational exponents and definable frames on the entire scheme.

* `Coframe` moves a flat module to a given free basis and identifies its matrix.
* `Valuation` computes derivatives and the Euler operator at every field-valued point of an affine model. It proves that the regularity and rational-exponent tests for its sheaf are exactly the valuative tests for the coordinate matrices.
* `Restriction` obtains an integral model in the chart ring from an arithmetic sheaf on its spectrum. It uses simultaneous divisibility across the generic components.
* `Theorem` applies algebraization to the local comparisons and the dense open criterion to the target.

The existence of a regular-singular realization over the whole scheme is an input here.

</details>

<a name="periodarithmeticcomparison"></a>

<details>
<summary>Comparing the realizations of a Betti sheaf · <code>PeriodArithmeticComparison</code></summary>

[Lean source](../PeriodArithmeticComparison.lean) · [Supporting files](../PeriodArithmeticComparison/)

`SharpPeriods.ArithmeticComparison.common` takes two comparisons of the same Betti germs with the horizontal cohomology germs of two algebraic bundles. Dualizing identifies their entire sheaves of horizontal solutions. `sheaves` starts instead with an isomorphism of the actual sheaves of horizontal cohomology.

`verified` proves that if one bundle is globally nilpotent and the other is regular singular then the latter is globally nilpotent and has rational exponents and definable frames. The theorem recovers a unique algebraic horizontal isomorphism realizing the prescribed comparison. The sheaf isomorphism itself is an input to this theorem.

</details>

## Removing apparent poles

Start with [a generic realization of relative cycles](#periodapparentperiods). The arc and frame results test meromorphic extension across the divisor. The lattice results give a finite module on the chart with the prescribed localized connection.

<a name="periodapparentperiods"></a>

<details>
<summary>Relative cycles and apparent poles · <code>PeriodApparentPeriods</code></summary>

[Lean source](../PeriodApparentPeriods.lean) · [Supporting files](../PeriodApparentPeriods/)

`SharpPeriods.ApparentPeriods.verified` gives a finite differential lattice from a generic arithmetic free realization of the relative cycles of a `GeometricPeriods.Pair`. The stable family is defined on a smooth scheme. The free realization need only live on a principal dense open of a coframed smooth affine scheme mapping to that base.

A `Link` identifies the relative Betti cycles fiberwise with the dual of an algebraic connection and sends local flat cycle sections to horizontal sections. `ofTransport` constructs it from agreement of the two path transports, and `compatible` uses a realization on a compatible base change. Local cycle classes through a basis give an entire flat basis by linearity and uniqueness of travel. It trivializes the connection above a small neighborhood of every point of the original base. The analytic and algebraic extension results then yield `lattice`.

For a link on the whole base, `Link.image` constructs the actual shifted derived realization of the relative image. `Link.period` verifies that its periods at every point equal evaluation on the supplied cycle identification. This step uses the dual cycle frame to identify the cohomology germs in both directions. The finite lattice alone is a module on the coordinate ring. Sheafification, continuation across the divisor and gluing are separate.

</details>

<a name="periodapparentcomplement"></a>

<details>
<summary>Paths in the complement of a divisor · <code>PeriodApparentComplement</code></summary>

[Lean source](../PeriodApparentComplement.lean) · [Supporting files](../PeriodApparentComplement/)

`SharpPeriods.ApparentComplement.verified` proves density and local path lifting for the map on complex points of a principal open in a smooth affine scheme with exact differential coordinates. The defining function must be a nonzerodivisor. The map need not be surjective. Given a neighborhood of a base point, any two points above a sufficiently small neighborhood can be joined above the original neighborhood.

`joined` treats the complement of the zero set of a holomorphic function on an open convex set in complex coordinate space. The restriction to the complex line through the endpoints has only countably many zeros. A small quadratic bend of the segment stays in the open set and avoids all these zeros for a suitable choice of its real height. `nearby` transports this path through an analytic inverse germ. `join_up` lifts it to the principal localization by evaluating fractions.

Density is proved separately by finding a nonzero coordinate polynomial divisible by the defining function. The resulting topological criterion `ConnectedLift` is formulated independently of schemes.

</details>

<a name="periodapparentdivisor"></a>

<details>
<summary>Transverse equations for a principal open subset · <code>PeriodApparentDivisor</code></summary>

[Lean source](../PeriodApparentDivisor.lean) · [Supporting files](../PeriodApparentDivisor/)

`SharpPeriods.ApparentDivisor.verified` proves `Claims` on a smooth complex affine algebra with exact differential coordinates. Inside the open subset defined by a nonzerodivisor, one can choose a principal dense open whose defining equation is transverse in a finite spanning family of constant coordinate directions. `poly_shrink` gives the equation as a polynomial in the coordinates.

Here transversality means that the equation is a nonzerodivisor, its principal ideal is radical, and its directional derivative is regular modulo this ideal. It permits singular points of the divisor. `Transverse.jets` and `Transverse.uniform` turn sufficiently many vanishing jets at the points where the derivative is nonzero into divisibility by powers of the equation. The latter handles countably many tests at once.

The proof clears denominators in the finite-dimensional generic fiber and factors a coordinate polynomial. Each prime factor excludes a proper vector subspace of directions. Multiplication by its pullback is regular by flatness. The quotient embeds in the reduced étale algebra above the generic point of the factor. This proves radicality and cancellation, which persist under products of distinct factors. The construction has no effective degree estimates.

</details>

<a name="periodapparentarcs"></a>

<details>
<summary>Selecting transverse arcs · <code>PeriodApparentArcs</code></summary>

[Lean source](../PeriodApparentArcs.lean) · [Supporting files](../PeriodApparentArcs/)

`SharpPeriods.ApparentArcs.verified` constructs a punctured complex disc in a principal open of a smooth complex affine scheme. The base point can be on its boundary. The curve lies over any given neighborhood of that point and has the prescribed constant velocity in differential coordinates. The directional derivative of an equation vanishing on the excluded locus must be nonzero at the point.

`local_inverse` derives analytic inverse germs for an arbitrary exact coframe by transporting it to an affine chart with a standard smooth presentation. `moving` and `lift_moves` prove the differential equation on every regular function. Finite generation makes the analytic neighborhood common to all functions.

`select` describes the graph of the curve on a sufficiently small punctured disc by polynomial conditions on regular functions. A small ball in affine generator coordinates selects the local inverse sheet. Its lift is unique by localization. The test records the disc parameter in two real coordinates. No estimates on the radius or degrees are made.

</details>

<a name="periodapparentlink"></a>

<details>
<summary>Unique continuation of a cycle comparison · <code>PeriodApparentLink</code></summary>

[Lean source](../PeriodApparentLink.lean) · [Supporting files](../PeriodApparentLink/)

`SharpPeriods.ApparentLink.verified` extends a partial identification of the cycle system with a flat bundle along a continuous dense map having the local path-lifting property of `ConnectedLift`. The partial identification must take every local flat cycle section to a horizontal section along paths in the source. The conclusion gives a unique `Link` agreeing with the partial identification at every point of the source.

The proof chooses a Betti basis and a local solution basis near a given point. A comparison at one nearby point determines a constant linear identification of these bases. Nearby source points can be joined above the neighborhood, so parallel transport shows agreement there. Two choices agree even at missing points by injectivity of parallel transport and density.

`principal` uses the complex points of a dense principal open. It starts with a cycle comparison there and an identification of two algebraic connections above that open. The target connection must already exist on the entire affine base. This theorem extends the comparison, independently of how the connection was constructed.

</details>

<a name="periodapparentframes"></a>

<details>
<summary>Local horizontal triviality at apparent singularities · <code>PeriodApparentFrames</code></summary>

[Lean source](../PeriodApparentFrames.lean) · [Supporting files](../PeriodApparentFrames/)

`SharpPeriods.ApparentFrames.verified` constructs a coherent differential lattice extending a free affine flat connection. The base has exact differential coordinates and the given connection is defined on a principal dense open with its own coframe. Its horizontal solutions have definable graphs on semialgebraic restrictions. `arithmetic` obtains this definability from generic global nilpotence.

`Framed` requires a full horizontal frame on the inverse image of a sufficiently small neighborhood of each point of the base. The entries are required only on the given principal open. They are allowed to have poles along its boundary. The proof derives their meromorphic behavior on transverse curves.

`Probe` identifies derivatives of pairings along one-dimensional arcs with the algebraic connection. `Levels` applies the period-graph result to horizontal sections on the selected semialgebraic disc. The last step combines the resulting meromorphic fundamental matrix with the finite-lattice theorem. Extension of a particular Betti comparison and sheafification are separate steps.

</details>

<a name="periodapparentmeromorphic"></a>

<details>
<summary>Meromorphic frames on curves · <code>PeriodApparentMeromorphic</code></summary>

[Lean source](../PeriodApparentMeromorphic.lean) · [Supporting files](../PeriodApparentMeromorphic/)

`SharpPeriods.ApparentMeromorphic.verified` produces a finite extension of a localized connection from meromorphic fundamental matrices on transverse arcs. The conclusion includes flatness and identification of the localization with the original system.

`extend` treats a holomorphic function on a punctured complex disc with definable level sets. The proof adapts the omission argument in [`PeriodCurveComparison`](curves.md#periodcurvecomparison) to a bounded disc. A nonconstant function has finite levels by the identity theorem and sharp finiteness of connected components. Baire's theorem gives an omitted disc near the puncture, so the reciprocal of a translate has a removable singularity.

`Mer.poles` clears the poles of the matrix and its inverse with one sufficiently large power of a vanishing analytic function. `Track.bound` first multiplies a basis vector by that power, then differentiates its pairings with the horizontal columns. The inverse matrix recovers the derivatives of the original vector after a second multiplication by the same power. This gives vanishing jets for all numerator expressions, at all orders at once.

`Curves` is an explicit hypothesis on the system here. It requires a horizontal frame on each indicated punctured arc. No uniform radius or pole order is needed.

</details>

<a name="periodapparentlattice"></a>

<details>
<summary>Finite differential lattices · <code>PeriodApparentLattice</code></summary>

[Lean source](../PeriodApparentLattice.lean) · [Supporting files](../PeriodApparentLattice/)

`SharpPeriods.ApparentLattice.verified` gives a finite module with flat connection on the base algebra whose localization is the prescribed free flat system. It assumes exact differential coordinates, a smooth complex base algebra and a principal localization at a nonzerodivisor. Its remaining hypothesis `Apparent` is a pointwise condition on jets of numerators. This module proves the algebraic part of the construction.

For each point and each transverse coordinate direction the exponent used to clear poles may depend on the point. It must work for all sufficiently large exponents and all orders of the covariant derivative. `lift_rows` uses the countable vanishing lemma to make this estimate uniform on the divisor. `common` produces a finite stable module from bounds on the powers of finitely many separate commuting operators. The set of elements with finite cyclic span for one operator is a module stable under every commuting differential operator.

The chosen equation may cut out additional points of the original principal open. `localized_span` proves that the lattice nevertheless generates the original system throughout that open. The ideal of coordinate polynomials that send the entire localized module into the span is nonzero and stable under all partial derivatives. Its simplicity gives the assertion. `Extension.horizontal` records compatibility with the original differential operators.

</details>

<a name="periodverygeneral"></a>

<details>
<summary>Countable tests on affine varieties · <code>PeriodVeryGeneral</code></summary>

[Lean source](../PeriodVeryGeneral.lean) · [Supporting files](../PeriodVeryGeneral/)

`SharpPeriods.VeryGeneral.verified` proves `Claims` over an uncountable algebraically closed field. For a countable sequence of countable sets of functions on an affine variety, pointwise eventual vanishing implies eventual uniform vanishing in the reduced coordinate ring. The ambient algebra may have nilpotents.

The proof uses the countable version of the Nullstellensatz. The spectrum lemma for countably spanned vector spaces shows that a countably generated field algebra has only scalar elements. To detect membership in a prime ideal, `prime` inverts the nonzero test functions in the fraction field of the prime quotient and then specializes at a maximal ideal. `detect` uses one such specialization for each minimal prime over the given ideal. `uniform` takes a common threshold for the resulting finite collection.

This is qualitative. The proof supplies no numerical upper bound on the threshold.

</details>

<a name="periodtensorconnection"></a>

<details>
<summary>Differential lattices as flat sheaves · <code>PeriodTensorConnection</code></summary>

[Lean source](../PeriodTensorConnection.lean) · [Supporting files](../PeriodTensorConnection/)

[`verified`](../PeriodTensorConnection/Theorem.lean) states projectivity and the extension on a principal open. A lattice consists of a finite module with a flat connection and a specified horizontal identification of its localization with the original free module.

- [Projective](../PeriodTensorConnection/Projective.lean) applies the Euler operator argument at maximal ideals to the connection on the tensor product. Finite presentation gives projectivity over the original ring.
- [Split](../PeriodTensorConnection/Split.lean) and [Model](../PeriodTensorConnection/Model.lean) split an idempotent on a free sheaf, compute its sections, and glue the scalar extensions of the connection on affine opens.
- [Compare](../PeriodTensorConnection/Compare.lean) and [Arithmetic](../PeriodTensorConnection/Arithmetic.lean) identify the fibers and all their commuting derivatives over the principal open. The generic point of every chart tests global nilpotence.
- [Values](../PeriodTensorConnection/Values.lean) and [Horizontal](../PeriodTensorConnection/Horizontal.lean) identify horizontal covectors and their evaluations on lattice sections. Clearing denominators proves preservation of parallel transport.

The input on the smaller open is global nilpotence. No prior regularity on the larger base is required.

</details>

## Algebraizing sections and maps

[Rationality on a principal open](#periodrationalfunctions) is a statement about holomorphic functions with definable graphs. Interpolation on étale fibers extends the argument to sections. Check the assumptions on the frames in the [result for maps of solution sheaves](#periodrationalmorphism).

<a name="periodrationalfunctions"></a>

<details>
<summary>Rationality of definable holomorphic functions on a principal open · <code>PeriodRationalFunctions</code></summary>

[Lean source](../PeriodRationalFunctions.lean) · [Supporting files](../PeriodRationalFunctions/)

`SharpPeriods.RationalFunctions.verified` proves that a holomorphic scalar function with definable graph on a principal open of complex affine space agrees there with a rational function. Definability uses the box language `Boxes.Leaves`. The precise output is a polynomial identity after multiplication by a nonzero polynomial. That polynomial can vanish at some points of the open set. No bound on its degree is asserted.

- `Rank` proves two alternatives for a linear system with any family of rows and finitely many columns over a domain. Either there is a nonzero kernel vector over the domain or the specialized systems have full rank off a single hypersurface.
- `Interpolation` and `Separate` prove rationality for continuous functions rational on all complex affine lines. For each possible degree the sections in one variable give a linear system over the polynomial ring in the remaining variables. If all had full generic rank, Baire category would give a parameter where every specialized system had full rank, contradicting rationality on that line. No uniform degree hypothesis is needed.
- `Theorem` handles polynomial substitution in the graphs and applies `CurveComparison.regular_of_definable` to each line that meets the principal open.

</details>

<a name="periodrationaletale"></a>

<details>
<summary>Interpolating on the fibers of an étale chart · <code>PeriodRationalEtale</code></summary>

[Lean source](../PeriodRationalEtale.lean) · [Supporting files](../PeriodRationalEtale/)

`SharpPeriods.RationalEtale.verified` proves simultaneous interpolation on the geometric fibers of any affine étale map to complex affine space. All fibers have finitely many points. On a principal dense open of the target, the same finite list of regular functions restricts to a basis of all scalar functions on each fiber. The source need not be a domain or a finite algebra over the base.

- `Basis` proves finite generic rank of an unramified finite type algebra over a domain by tensoring with the fraction field. Multiplication by finitely many algebra generators makes the generic freeness theorem applicable. A common denominator gives bases after arbitrary field specialization away from its zeros.
- `Fiber` uses the splitting of an unramified finite type algebra over the complex numbers and the correspondence of geometric points under tensor base change.
- `Theorem` specializes to an étale coordinate map, including maps arising from differential coordinates of a smooth algebra. A `Table` determines unique interpolation coefficients and an invertible evaluation matrix at each point of the principal open. The coefficients are defined even for input functions with no continuity assumption.

</details>

<a name="periodrationalsections"></a>

<details>
<summary>Algebraicity of holomorphic sections on an étale chart · <code>PeriodRationalSections</code></summary>

[Lean source](../PeriodRationalSections.lean) · [Supporting files](../PeriodRationalSections/)

`SharpPeriods.RationalSections.verified` proves generic algebraicity of holomorphic scalar functions with box-definable graphs on an affine étale chart. For a horizontal vector satisfying a linear differential system with regular coefficients on a smooth chart, it constructs a unique regular algebraic vector solving the same equations on the whole chart. The statement includes disconnected charts. It gives no effective degree bound.

- `Analytic` gives the germs of local inverse coordinates and proves that the fiber interpolation coefficients are holomorphic by Cramer's rule.
- `Definable` expresses the same coefficients as the unique solution of equations tested on all complex points of one fiber.
- `Generic` uses `RationalFunctions` to find polynomial denominators in the target coordinates. It proves differential simplicity of the polynomial ring by minimizing total degree.
- `Horizontal` computes the chart derivatives of regular functions. The ideal of common denominators is stable under each coordinate derivative for a horizontal vector, hence contains 1. Étale flatness, generic reducedness and the Jacobson property make complex point evaluation faithful.
- `Theorem` recovers the algebraic equations and uniqueness. The hypothesis on the graph refers to the affine presentation `AffineRings.Affine`. `algebraic_of_generic` can instead use a generic rationality certificate.

</details>

<a name="periodrationalmorphism"></a>

<details>
<summary>Algebraization of morphisms of solution sheaves · <code>PeriodRationalMorphism</code></summary>

[Lean source](../PeriodRationalMorphism.lean) · [Supporting files](../PeriodRationalMorphism/)

`SharpPeriods.RationalMorphism.verified` gives full faithfulness for flat algebraic bundles with definable frames on a smooth complex scheme. The solution spaces here are duals, so a map of horizontal solution sheaves from F to G gives a unique morphism from the algebraic sheaf of G to that of F. It intertwines their flat connections on every affine open. `regular_iso` takes a rational connection, a regular-singular one and an isomorphism of their solution sheaves and recovers a unique algebraic isomorphism in the reverse direction.

* `Inverse` and `Horizontal` compute the intertwining differential equation from the analytic equations for local fundamental solutions of the two bundles.
* `Frame` trivializes a pulled-back solution sheaf along a contraction by lifting the homotopy. `Definable` works on the faces of a semialgebraic triangulation. The linear equations determining the intertwiner use graphs of horizontal solutions and their images. The resulting definability and differential equations give algebraic matrix entries by [`PeriodRationalSections`](#periodrationalsections).
* `Gluing` and `Sections` separate sections by complex evaluations, glue the local pullbacks by the sheaf axiom, and prove compatibility with the connection in all directions.
* `Equivalence` and `Theorem` construct the dual action of a bundle morphism, establish the bijection on morphisms and recover isomorphisms.

Frames need only be definable piecewise on semialgebraic parameter sets. The solution map need not be given by algebraic or definable functions in the hypotheses. There is no requirement that the smooth base be irreducible or admit a single global frame.

</details>

<a name="periodrationaltransport"></a>

<details>
<summary>Algebraic comparison of horizontal dual local systems · <code>PeriodRationalTransport</code></summary>

[Lean source](../PeriodRationalTransport.lean) · [Supporting files](../PeriodRationalTransport/)

`SharpPeriods.RationalTransport.verified` concerns two algebraic connections on finite locally free sheaves over the same smooth complex scheme. It compares their local systems of horizontal duals. The linear morphism acts on solution fibers, so its direction is contravariant on underlying bundles.

- `Sheaf` identifies three conditions on a family of linear maps. It respects local horizontal solutions, is continuous on their étalé spaces, or intertwines parallel transport on the fundamental groupoid. A fiberwise isomorphism satisfying these conditions has a horizontal inverse.
- `Monodromy` transfers the full analytic disc test `AlgebraicBundle.Quasi` along an isomorphism and compares deck matrices for two frames on a common disc.
- `Charts` constructs a simultaneous chart near every scheme point and proves transfer for injective and surjective morphisms of local systems.
- `Relations` allows an arbitrary subsystem followed by a quotient, specified by a graph in each pair of fibers that is compatible with parallel transport. A loop on an algebraic punctured disc acts on the graph by the two deck matrices. A power annihilating monodromy on the source annihilates it on the subquotient.
- `Theorem` combines the local system criteria. If the source satisfies the curve condition `Rational` and the receiving bundle is `RegularSingular`, the receiving bundle satisfies `Rational` and has `DefinableFrames`.

The curve condition tests every place of an algebraic curve, including places outside the base. The full `Quasi` condition also tests holomorphic punctured discs without any meromorphicity requirement. Its transfer along an isomorphism assumes that condition on one side. The curve theorem only needs monodromy on algebraic probes.

</details>

<a name="periodregularsections"></a>

<details>
<summary>Individual algebraic sections of the period bundle · <code>PeriodRegularSections</code></summary>

[Lean source](../PeriodRegularSections.lean) · [Supporting files](../PeriodRegularSections/)

[Theorem.lean](../PeriodRegularSections/Theorem.lean) gives `SharpPeriods.RegularSections.verified`. A choice of cohomology class in each fiber is the image of a global algebraic section exactly when its row coordinates on algebraic charts are holomorphic and are meromorphic at the missing point of every meromorphic arc. The representing section is unique, and can be recovered on every Zariski open.

[Local.lean](../PeriodRegularSections/Local.lean) proves holomorphy for horizontal germs by pairing with a horizontal frame of the dual. [Scalar.lean](../PeriodRegularSections/Scalar.lean) applies the projective arc criterion to the scalar and 1. [Gluing.lean](../PeriodRegularSections/Gluing.lean) glues the regular sections over the original scheme. A pointwise independent finite family passing the test spans an algebraic subbundle.

</details>
