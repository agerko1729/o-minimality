# Deligne filtrations on pairs and families

[Guides by topic](../README.md#guides-by-topic) · [Module index](modules.md) · [Proof of Theorem 1.1](../../../../docs/SharpPeriods.md)

Which filtrations does integration place on relative Betti cohomology? For a general pair, start with the [criterion using a diagram of pure schemes](#perioddeligneterms). For a separated complex scheme of finite type and dimension at most one, the [curve theorem](#perioddelignecurves) constructs both filtrations for any closed marking.

For families, distinguish three conclusions on a smooth stratum. The filtrations can vary algebraically and satisfy transversality, the graded polarizations can be parallel, and the variation can pass the two boundary tests for admissibility. The [proper curve family theorem](#perioddeligneintrinsicfamilies) shows where the last conclusion needs extra input in degree one.

## Topics

Choose a topic, then expand a note for the hypotheses, results and Lean files.

- [From weight layers to a mixed complex](#from-weight-layers-to-a-mixed-complex)
- [Resolving a pair by pure schemes](#resolving-a-pair-by-pure-schemes)
- [A closed inclusion with pure source and target](#a-closed-inclusion-with-pure-source-and-target)
- [One frame for both filtrations](#one-frame-for-both-filtrations)
- [Smooth strata and the original fibers](#smooth-strata-and-the-original-fibers)
- [Integral polarizations on weight quotients](#integral-polarizations-on-weight-quotients)
- [Keeping polarizations parallel](#keeping-polarizations-parallel)
- [Passing a variation through a map](#passing-a-variation-through-a-map)
- [Marked lines and rational curves](#marked-lines-and-rational-curves)
- [Descending through a finite modification](#descending-through-a-finite-modification)
- [Normalizing and completing an integral curve](#normalizing-and-completing-an-integral-curve)
- [Assembling singular and reducible curve pairs](#assembling-singular-and-reducible-curve-pairs)
- [Reading the filtrations on a curve](#reading-the-filtrations-on-a-curve)
- [Replacing a moving marking](#replacing-a-moving-marking)
- [Proper curve families and singular presentations](#proper-curve-families-and-singular-presentations)
- [Moving marks on a fixed open curve](#moving-marks-on-a-fixed-open-curve)
- [Tests and common strata for curve families](#tests-and-common-strata-for-curve-families)
- [Fixed curves, isotrivial families and varying quotients](#fixed-curves-isotrivial-families-and-varying-quotients)

## From weight layers to a mixed complex

Begin with the [mixed Hodge complex theorem](#perioddelignecomplex). It requires strictness and opposition on each weight layer, together with compatible real structures. The [diagram construction](#perioddelignediagram) shifts weights by the diagram degree. For pure terms this gives a [test on Betti cycles](#perioddeligneorthogonal) for membership in a weight step.

<a name="perioddeligne"></a>

<details>
<summary>The linear algebra of one step of Deligne's weight filtration · <code>PeriodDeligne</code></summary>

[Lean source](../PeriodDeligne.lean) · [Supporting files](../PeriodDeligne/)

`SharpPeriods.Deligne.verified` proves the closed proposition `Claims`.

* `Filtration` defines decreasing filtrations of graded complexes and their images in cohomology. The criterion `Filtration.mem` uses homogeneous cocycles.
* `Flags` keeps the two Hodge flags separate. `Mixed W b l` says the induced flags on each quotient W(i+1)/W(i) are opposed in weight b+i. The proof of `top_weight` uses strictness to show that the image of a pure source of the top weight meets no earlier weight.
* `Splice` treats five terms of an exact sequence. The two connecting maps preserve the flags. The two middle maps are strict. Opposition on the preceding weight filtration and purity of the two new source terms imply opposition on the extended filtration. In particular the lower weights pull back with their original flags despite the possible kernel of the inclusion on cohomology.
* `Real` treats conjugate flags, transfer by a linear isomorphism, and the comparison of mixed filtrations under a map that preserves them in one direction.

The weight parameter b is an integer. The statements concern complex vector spaces and include a construction with conjugation from a full Betti lattice. A geometric application must still produce the pure pieces, the real structure, and the filtered exact sequence.

</details>

<a name="perioddelignecomplex"></a>

<details>
<summary>The mixed Hodge complex theorem · <code>PeriodDeligneComplex</code></summary>

[Lean source](../PeriodDeligneComplex.lean) · [Supporting files](../PeriodDeligneComplex/)

`SharpPeriods.DeligneComplex.verified` proves `Claims`. The theorem is linear algebra on complexes. It uses ordinary cohomology of the successive weight subquotients. It needs no convergence or dimension bound on the cochain spaces.

* `Band` forms homogeneous cycles and boundaries in a quotient of nested subcomplexes and constructs the long exact sequence. A negative degree is zero.
* `Strict` proves strictness of the inclusion and projection on cohomology and gives a criterion for strictness of the differential on the extension.
* `Levels.Hypotheses` requires strictness of the Hodge filtration on each graded differential, and opposed flags in weight k+b+i on degree k of the ith weight layer. `Levels.Reality` specifies compatible conjugations on the terms of the long exact sequences.
* `Levels.Hypotheses.result` proves opposition at every stage by induction. In particular, `mixed` and `strict_total` apply to the original cohomology and differential when the final weight step is exhaustive. `weight_boundary` gives a primitive one weight step higher for every homogeneous boundary. `both` preserves its Hodge step as well. These are the boundary criteria for degeneration at E₂ in weight and E₁ in Hodge degree.
* `Passage` accepts zigzags of quasi-isomorphisms on the weight layers. It transfers a real structure from the Betti side. `Passage.total_weight` and `Passage.mixed` identify the weight filtration by its cocycles after comparison.

The integer b is the lowest allowed weight index on the cochains. The lowest possible cohomological weight in degree k is k+b. These statements include only the real structure and the two filtrations. Rationality of the weights, integrality and polarizability require separate arguments in geometric applications.

</details>

<a name="perioddelignediagram"></a>

<details>
<summary>Filtrations on the total complex of a geometric diagram · <code>PeriodDeligneDiagram</code></summary>

[Lean source](../PeriodDeligneDiagram.lean) · [Supporting files](../PeriodDeligneDiagram/)

`SharpPeriods.DeligneDiagram.verified` proves `Claims`. The complexes and maps are the blocks and partitions used for the comparison by integration in [`PeriodAlgebraicBundleDiagram`](comparison.md#periodalgebraicbundlediagram).

The weight filtration on each node is indexed using total degree. An arrow must take a weight step into the preceding step at the target. Hodge steps are preserved. This is the usual shift of the weight filtration by the diagram degree. The signed vertical differential has the same cycles and boundaries on the associated graded as the unscaled node differentials.

* `Weights.split` identifies the cohomology of a weight grade with the product of the corresponding node groups. `Weights.member` identifies its filtration by filtered cocycles.
* `Maps.bridge` constructs the comparison on the total complex and each node from a diagram map inducing an isomorphism on the weight grades. Bridges compose and invert.
* `Conjugates.reality` constructs a real structure from coefficient conjugation on the nodes and real incidence weights.
* `Bridge.mixed` proves strictness of the total Hodge differential and opposition on weight grades after comparison. It requires the purity and strictness hypotheses **on the nodes only**.

These results allow internal weight filtrations on the nodes. For example a complex of logarithmic forms could have an internal filtration by the number of logarithmic factors. This group does not assert the existence of a compactification or verify the Hodge theorem for its boundary strata.

</details>

<a name="perioddeligneshift"></a>

<details>
<summary>Internal degrees in a diagram of pure complexes · <code>PeriodDeligneShift</code></summary>

[Lean source](../PeriodDeligneShift.lean)

`SharpPeriods.DeligneShift.verified` constructs a `DeligneGeometry.Resolution` from graded complexes at the nodes of a finite diagram. The assumptions are degreewise strictness and opposedness for the individual form filtrations, a comparison through filtered maps on the diagram, and coefficient conjugation on ordinary singular cochains. The real involution on a node is determined by the comparison. No real involution on differential forms is assumed.

`lift` builds comparisons from maps inducing isomorphisms in each internal degree. Such comparisons can be composed and inverted. `Pure.resolution` and `realizes` give strictness of the total form filtration and identify the shifted weights. In cohomological degree $k$, weight $n$ is computed by cochains supported at diagram levels at least $k-n$. The form filtration uses the internal form degrees without a shift. This criterion is for ordinary pure nodes. Open terms with mixed cohomology generally need their own internal weights.

</details>

<a name="perioddelignesubdiagram"></a>

<details>
<summary>Restrictions of total complexes · <code>PeriodDeligneSubdiagram</code></summary>

[Lean source](../PeriodDeligneSubdiagram.lean)

`SharpPeriods.DeligneSubdiagram.verified : Claims` proves that retaining an ordered subsequence of the vertices of a Čech cover retains every incoming edge at the corresponding intersections, with the same coefficients and levels. The marked vertex stays fixed.

For any such correspondence of diagram shapes, commuting maps on individual complexes induce a map on the total complexes. It preserves the filtration by simplicial level at each shifted weight, even when the two shapes have different maximal levels.

</details>

<a name="perioddelignecolumns"></a>

<details>
<summary>The simplicial weight filtration and the actual integration map · <code>PeriodDeligneColumns</code></summary>

[Lean source](../PeriodDeligneColumns.lean) · [Supporting files](../PeriodDeligneColumns/)

`SharpPeriods.DeligneColumns.verified` proves `Claims`.

For a diagram of pure complexes the weight filtration on cochains is by support in the higher diagram levels. `depth` is the sum of the levels, an upper bound used for finite indexing. The column of level r enters in cochain weight −r. In degree k its associated graded cohomology has weight k−r. This construction can also be used with entire Čech complexes as nodes.

For a diagram of smooth affine algebras, `integral` is a zigzag through the tame singular cochains. `integration` identifies its total comparison with the existing graded integration map. `weight_eqn` identifies the images of the column filtration by differential forms and by ordinary singular cochains. These comparisons need no purity hypotheses.

`total` derives a pair of opposed filtrations on each weight grade of the dual of diagram homology from purity and strictness on the nodes. The conjugation is constructed by conjugating the coefficients of the ordinary singular cochains and passing through the perfect pairing. The weight is determined by the support of cocycles. The Hodge flag is determined by filtered cocycles evaluated by integration.

A general noncompact smooth affine node need not carry a pure Hodge structure of weight equal to cohomological degree. The column filtration alone is appropriate when the hypotheses of `Purity` hold. General open nodes may have higher weights from poles on the boundary. [`PeriodDeligneDiagram`](#perioddelignediagram) allows such internal weight filtrations.

</details>

<a name="perioddelignerational"></a>

<details>
<summary>Rationality on actual relative Betti groups · <code>PeriodDeligneRational</code></summary>

[Lean source](../PeriodDeligneRational.lean) · [Supporting files](../PeriodDeligneRational/)

`SharpPeriods.DeligneRational.verified` proves `Claims`.

The objects on the Betti side are Mathlib relative singular homology and its complex dual. The integral lattice consists of classes taking integral values on the image of integral homology. For scheme fibers the comparison uses the actual scheme fiber, the pointwise topological fiber, and the augmented hypercover diagram.

* `Post` proves a descent criterion for rational subspaces. One tests closure under projections of values on integral cycles by arbitrary rational linear functionals on the complex numbers. It also proves that additive operators on coefficients commute with the differential of a diagram with rational incidence weights.
* `Augment` compares these operations with Mathlib coefficient change. It evaluates relative cocycles on the images of simplices and uses perfectness on the diagram to pass from equality of values to equality modulo boundaries.
* `real` and `fiber_real` identify coefficientwise conjugation with the conjugation determined by the original integral Betti lattice. `defined` and `fiber_rational` prove rationality for the images of all subcomplexes stable under the coefficient operations.
* `fiber_columns` specializes this result to all simplicial weight steps of the available hypercovers, in every degree covered by the truncation. The result applies to arbitrary singular fibers of the geometric pairs in the statement.

Neither rationality nor compatibility with conjugation requires a Hodge theorem. Without properness or a boundary correction, the simplicial filtration of a smooth affine hypercover alone need not be Deligne's full weight filtration.

</details>

<a name="perioddeligneorthogonal"></a>

<details>
<summary>The simplicial description of weights on Betti cohomology · <code>PeriodDeligneOrthogonal</code></summary>

[Lean source](../PeriodDeligneOrthogonal.lean)

`SharpPeriods.DeligneOrthogonal.verified : Claims` expresses the weight step Wₙ in degree k as the annihilator of all total cycles supported in simplicial levels strictly less than k−n. The test evaluates the functional on the corresponding ordinary relative homology classes. This formula applies to the weight construction on resolving diagrams with pure terms.

The underlying duality result only requires the cohomological resolution and cancellation in the diagram. It proves both implications by extending a functional on cycles through projection onto the retained nodes. `above`, `below` and `negative` bound the possible weights without requiring finite dimension of the individual chain spaces.

</details>

<a name="perioddelignegeometry"></a>

<details>
<summary>Geometric comparison of mixed Hodge filtrations · <code>PeriodDeligneGeometry</code></summary>

[Lean source](../PeriodDeligneGeometry.lean) · [Supporting files](../PeriodDeligneGeometry/)

`SharpPeriods.DeligneGeometry.verified` proves `Claims`.

`Mixed L` consists of an increasing rational filtration W, a decreasing filtration F, and opposition on the weight grades with the canonical conjugation of a full Betti lattice L. Both filtrations are indexed by all integers. `Mixed.pure` proves the usual pure opposition statement on each quotient with the conjugation of its induced lattice. `Mixed.Maps.joint` gives strictness simultaneously for both filtrations.

`Model` specifies a cochain computation in a given degree. A zigzag of comparison-compatible filtered cochain maps induces the same filtrations on the original lattice by `Model.Connected.agree`. The maps need only preserve the filtrations in one direction. The models can use different finite ranges of weight indices.

`Resolution` gives a criterion on a diagram computing the relative homology of a pair. It asks for a filtered comparison on the weight layers, stability of the Betti filtration under coefficient operations, and the strictness and opposition conditions on the graded pieces of the forms. The output `geometric` is a model on the actual scheme fiber. The weight is the image of the prescribed Betti subcomplex. The Hodge filtration is the image of the specified filtered forms. For the ordinary pure-column case, `ordinary`, `computes` and `evaluates` derive the comparison from integration.

The criterion applies to singular fibers. It does not assert that a logarithmic compactification satisfying the criterion exists for every such fiber, that arbitrary presentations admit filtered common refinements, or that the resulting structure is graded-polarizable. It is a fiberwise theorem.

</details>

## Resolving a pair by pure schemes

The [criterion on scheme diagrams](#perioddeligneterms) requires a resolution of relative homology and pure terms. The affine charts used to compute each term need not themselves be pure. Compare [independence of the chart choices](#perioddelignecanonical) for one diagram with [agreement between diagrams](#perioddelignenatural), which requires maps relating them.

<a name="perioddeligneterms"></a>

<details>
<summary>A scheme diagram with pure terms · <code>PeriodDeligneTerms</code></summary>

[Lean source](../PeriodDeligneTerms.lean)

`SharpPeriods.DeligneTerms.verified` gives a mixed Hodge structure on the ordinary relative Betti cohomology of a pair whose homology is computed in the indicated degree by a finite diagram of pure schemes. `Pure X` requires smoothness, quasi-compactness, separation, strictness of the intrinsic form filtration and opposedness of its steps on the integrated absolute cohomology of $X$. These ordinary form assumptions are intended for smooth proper terms. They refer to individual schemes and can be proved on independent affine covers.

Compatible finite covers exist when each scheme has the affine-neighborhood property. `grid`, `model` and `resolution` build the diagram of chart rings and all comparison maps from scheme morphisms. `weight` identifies the weight filtration using only the outer diagram and its map on Betti cohomology. `computes` characterizes the Hodge filtration by representatives of prescribed ordinary form degree.

This theorem assumes formal cancellation and rational coefficients in the scheme diagram, its resolution of relative homology in the desired degree and finite generation of integral homology of the original pair. It does not assert existence of a pure resolution for every scheme pair.

</details>

<a name="perioddeligneexamples"></a>

<details>
<summary>Explicit pure schemes for mixed descent · <code>PeriodDeligneExamples</code></summary>

[Lean source](../PeriodDeligneExamples.lean)

`SharpPeriods.DeligneExamples.verified : Claims` supplies the absolute criteria and common affine neighborhoods for complex projective spaces of all dimensions and the smooth projective curves in the two families of `PureHyperHodge`. They are the reciprocal models of y² = x²ᵍ⁺² + 1 and y² = x²ᵍ⁺¹ + x with g positive for the second family. The projective space and curve computations use `PureProjective` and `PureHyperHodge`.

Every affine étale ℂ-scheme also satisfies the criterion. For the latter case, ordinary differential forms in positive degree vanish and the proof computes the filtration on a single affine chart. The relative construction applies to every supplied closed immersion between these schemes with its indicated source and target. It computes mixed cohomology in every degree and includes zero-dimensional marked schemes.

</details>

<a name="perioddelignelayouts"></a>

<details>
<summary>Simultaneous affine covers of scheme diagrams · <code>PeriodDeligneLayouts</code></summary>

[Lean source](../PeriodDeligneLayouts.lean)

`SharpPeriods.DeligneLayouts.verified` proves the existence of compatible finite affine covers for finite diagrams of quasi-compact schemes satisfying the affine-neighborhood property. Each arrow lands in the chart with the same index as the source chart. The schemes may be singular.

The proof collects the images of any finitely many points under all composites and chooses affine neighborhoods in order of diagram level. Quasi-compactness extracts finite subcovers at all nodes simultaneously. The affine-neighborhood property holds for affine schemes and for the actual Proj of a complex graded ring generated in degree one. It passes through affine morphisms, including closed immersions, and open immersions. The proof shrinks around finitely many prime ideals using avoidance by a linear combination over the infinite field.

The diagram shape increases level by one on each edge. No estimate on the number of charts is claimed.

</details>

<a name="perioddelignegrid"></a>

<details>
<summary>Mixed cohomology from affine presentations of pure nodes · <code>PeriodDeligneGrid</code></summary>

[Lean source](../PeriodDeligneGrid.lean)

`SharpPeriods.DeligneGrid.verified` applies to a finite diagram whose individual terms have compatible presentations by finite smooth affine diagrams of a common shape. The inner terms resolve absolute homology. This allows compact nonaffine varieties to be the terms in the outer diagram.

The proof builds the actual comparison by integration on each affine chart, restriction to tame singular simplices, and the augmentation from ordinary cochains. `Model.identifies` identifies the induced comparison on each outer node by its values on cycles, and `Model.real` identifies the induced conjugation with that from integral homology. The hypotheses in `Model.Criteria` are strictness of the ordinary form filtration inside each node and opposedness on that node's integrated cohomology. The outer diagram can represent a singular or relative object.

`Model.resolution` produces the filtered comparison used by `DeligneGeometry`. In degree $k$ the weight filtration truncates in the outer diagram level starting at $k-n$. The Hodge filtration truncates in form degree alone. The inner affine charts do not have to be pure. This theorem requires the presentations, the cohomological node conditions and a homological identification of the target for an application to a particular scheme pair.

</details>

<a name="perioddelignegridmap"></a>

<details>
<summary>Naturality through two diagram levels · <code>PeriodDeligneGridMap</code></summary>

[Lean source](../PeriodDeligneGridMap.lean)

`SharpPeriods.DeligneGridMap.verified : Claims` checks the comparison and the two filtrations. A link consists of algebraic maps between the affine terms of two grids, commuting both with the outer diagram and with the inner diagram. It can also change the diagram shapes, provided each node retains its level and incoming edges with their coefficients.

`characterized` determines the comparison by equating integration with tame restriction of the augmented ordinary cohomology class. `Link.natural` proves compatibility with pullback on the whole cohomology group. It uses smoothness and the resolution at each node, and works with arbitrary coordinate presentations. `Link.morphism` induces a morphism of mixed structures when the individual terms satisfy the purity hypotheses and the comparison with the target pair intertwines a rational cohomology map.

</details>

<a name="perioddeligneaugmentation"></a>

<details>
<summary>Cochain augmentation of a resolving diagram · <code>PeriodDeligneAugmentation</code></summary>

[Lean source](../PeriodDeligneAugmentation.lean)

`SharpPeriods.DeligneAugmentation.verified` gives a degreewise comparison from ordinary singular cochains to the total cochains of a finite diagram resolving absolute singular homology. The two inputs are the vanishing of the weighted first face sum after projection and the homological resolution in the indicated degree. The theorem identifies the induced functional by its value on every cycle representative. The resulting Kronecker pairing is independent of the diagram.

For rational diagram weights and finitely generated integral Betti homology, it identifies coefficient conjugation with conjugation defined by the ordinary integral lattice. The diagram itself need not be smooth or come from schemes.

</details>

<a name="perioddelignepullback"></a>

<details>
<summary>Relative Betti pullback through a resolving diagram · <code>PeriodDelignePullback</code></summary>

[Lean source](../PeriodDelignePullback.lean)

`SharpPeriods.DelignePullback.verified : Claims` identifies the map on total cycles and the dual cohomology map with the ordinary singular maps of the target pairs. Two diagram shapes may differ by a level-preserving map retaining all incidences at the incoming faces. The augmentation need only commute at level zero.

The cycle calculation allows different nodes of the source to land at the same node of the target. Naturality is proved before any purity or smoothness assumptions. Both diagrams have to resolve the corresponding pairs in the degree under consideration.

</details>

<a name="perioddelignecanonical"></a>

<details>
<summary>Independence of the compatible affine covers · <code>PeriodDeligneCanonical</code></summary>

[Lean source](../PeriodDeligneCanonical.lean)

`SharpPeriods.DeligneCanonical.verified : Claims` compares the filtrations on actual relative Betti cohomology computed using any two compatible systems of affine charts, intersections, and coordinate frames for a fixed resolving diagram of schemes. Concatenating the two ordered covers gives a third. Restrictions to either subsequence give maps of the complexes of forms; after integration and augmentation they induce the identity on the fixed lattice. Strictness identifies the filtered structures.

`determines` gives existence and uniqueness when some compatible affine cover exists. `existsUnique` supplies the cover for diagrams satisfying the common affine neighborhood property. Each node must satisfy the intrinsic purity criterion in `DeligneTerms.Pure`. Independence in this statement concerns the charts and coordinates used to compute one resolving diagram. A change of the resolving diagram itself requires a comparison between diagrams.

</details>

<a name="perioddelignenatural"></a>

<details>
<summary>Strict pullback along scheme maps · <code>PeriodDeligneNatural</code></summary>

[Lean source](../PeriodDeligneNatural.lean)

`SharpPeriods.DeligneNatural.verified : Claims` gives strictness of ordinary relative Betti pullback for both filtrations whenever a morphism of the resolving scheme diagrams lifts the map of pairs. The schemes have to satisfy the individual purity criterion, and compatible finite affine covers must exist for each diagram. The proof constructs synchronized covers for the map itself by intersecting an affine source chart with the preimage of an affine target chart and using separatedness.

`Resolution` packages these geometric data. `Resolution.agrees` proves equality of the mixed structures for two resolutions related by a zigzag of augmented regular maps. These maps may retain all incoming faces while changing the shapes. The comparison does not require the same chart selections, coordinates or maximal simplicial level. Existence of a zigzag between arbitrary resolutions is an additional geometric question.

</details>

## A closed inclusion with pure source and target

If both schemes satisfy the absolute purity criterion, the [relative construction](#perioddeligneintrinsic) works on every affine cover. In degree $k$, the [weight step](#perioddelignepairweights) at $k-1$ is the kernel of forgetting the marking. The [comparison of integration maps](#perioddelignecomparison) explains how the marked Čech complex computes the Hodge steps.

<a name="perioddelignepairs"></a>

<details>
<summary>Closed pairs with pure ambient and marked schemes · <code>PeriodDelignePairs</code></summary>

[Lean source](../PeriodDelignePairs.lean)

`SharpPeriods.DelignePairs.verified : Claims` gives the canonical mixed Hodge structure on relative singular cohomology of a closed pair over ℂ when each of its two schemes satisfies the intrinsic absolute purity criterion in `DeligneTerms.Pure`. This includes strictness of the individual complexes of forms and opposition of the induced filtrations. The scheme and topology hypotheses in that class include smoothness, separatedness and quasi-compactness.

The argument constructs the two term diagram, its comparison with relative singular chains and its compatible affine covers. No additional simultaneous affine neighborhood or hypercover hypothesis is needed. The mixed structure is independent of all its coordinate choices in every degree. Pullback along every commutative square of such pairs is strict for both filtrations.

</details>

<a name="perioddeligneintrinsic"></a>

<details>
<summary>The intrinsic Hodge and weight filtrations of a closed pair · <code>PeriodDeligneIntrinsic</code></summary>

[Lean source](../PeriodDeligneIntrinsic.lean)

`SharpPeriods.DeligneIntrinsic.verified : Claims` computes both filtrations directly on the original ordinary relative Betti group. For a closed inclusion of two individually pure schemes, the usual algebraic Čech complex for the pair is strict. Its form-degree filtration, transported by integration, and the two weights from forgetting the marking determine a unique mixed Hodge structure on the integral Betti lattice. The period identity holds on every affine cover and every coordinate presentation.

The proof first takes the inverse images of an ambient affine cover on the closed subscheme. Universal properties identify its affine intersections with the marked intersections. The two relative comparisons agree on the nose by `DeligneComparison`, and the ordinary relative filtration is already independent of the cover. The type `DeligneTerms.Pure` is a hypothesis on the two absolute schemes. The strictness and mixed structure of the pair are conclusions.

</details>

<a name="perioddelignepairweights"></a>

<details>
<summary>Weights for a closed pair · <code>PeriodDelignePairWeights</code></summary>

[Lean source](../PeriodDelignePairWeights.lean)

`SharpPeriods.DelignePairWeights.verified : Claims` computes the entire weight filtration of the intrinsic mixed structure on a closed pair with pure terms. In degree k the step at k−1 is the kernel of the map to the cohomology of the ambient space. Steps below k−1 vanish and steps at or above k equal the entire group.

The kernel computation applies to the ordinary singular diagram of any embedded topological pair. It identifies the cycles that have zero marked component with the absolute cycles in the ambient space and uses the orthogonality criterion.

</details>

<a name="perioddelignecech"></a>

<details>
<summary>Ordinary form degrees on the complex points of a smooth pair · <code>PeriodDeligneCech</code></summary>

[Lean source](../PeriodDeligneCech.lean)

`SharpPeriods.DeligneCech.verified` relates the augmentation of a finite Čech diagram to the comparison furnished by the algebraic-period construction. For smooth quasi-compact separated scheme pairs over the complex point, `actual` identifies the images of the truncated affine Čech complexes with the canonical form filtration on relative singular cohomology. It applies to every finite affine cover, system of affine intersections and embedding used for computing integrals. `integral` and `polarized` identify the integral lattice and transfer any polarization for these steps.

This is the ordinary filtration by Kähler form degree. On nonproper terms this filtration need not give Deligne's Hodge filtration. The result enables the use of a pure proper comparison on individual terms of a resolution.

</details>

<a name="perioddelignecechweights"></a>

<details>
<summary>Computing weights on a relative affine cover · <code>PeriodDeligneCechWeights</code></summary>

[Lean source](../PeriodDeligneCechWeights.lean)

`SharpPeriods.DeligneCechWeights.verified` gives the exact image of the algebraic support filtration under integration in every degree of a closed pair of pure schemes. The row is zero on ambient intersections and one on marked intersections. Thus weight uses the relative cone degree, independently of the number of affine charts that occur in an intersection.

The proof regroups the complex into two rows and transports supported cocycles in both directions. It works on every affine cover and uses the unmarked purity and strictness hypotheses in `DeligneTerms.Pure` for both schemes.

</details>

<a name="perioddelignemarkedfaces"></a>

<details>
<summary>Incidences of the marked Čech nerve · <code>PeriodDeligneMarkedFaces</code></summary>

[Lean source](../PeriodDeligneMarkedFaces.lean)

`SharpPeriods.DeligneMarkedFaces.verified : Claims` identifies the simplices with an unmarked copy and a marked copy of each ordinary Čech intersection. It proves the full incoming differential formula with arbitrary module coefficients. The component from adding the marked vertex has sign +1. The other coefficients change sign on the marked part.

</details>

<a name="perioddelignecone"></a>

<details>
<summary>Splitting the marked nerve into two complexes · <code>PeriodDeligneCone</code></summary>

[Lean source](../PeriodDeligneCone.lean)

`SharpPeriods.DeligneCone.verified : Claims` assembles compatible component maps into a map on total complexes. The target is the cone of the restriction between two ordinary Čech complexes. Its marked part is shifted by one degree. The proof handles the redundant empty intersections explicitly and proves bijectivity when each nonredundant component map is bijective.

</details>

<a name="perioddelignecomparison"></a>

<details>
<summary>Equality of the two relative integration maps · <code>PeriodDeligneComparison</code></summary>

[Lean source](../PeriodDeligneComparison.lean)

`SharpPeriods.DeligneComparison.verified : Claims` compares the integration map for a marked Čech diagram with the integration map for a pair of ordinary Čech diagrams. Both resolve the same topological pair, and the component maps align the augmentations at the unmarked vertices of level zero. Smoothness is required on the two ordinary diagrams.

The proof first lifts a singular cocycle representing any relative Betti functional. Its inverse image in each resolving complex is supported at simplicial level zero. These explicit representatives make the Betti comparison commute. Together with integration on tame chains, the result identifies every period and, for isomorphic component presentations, every Hodge step.

</details>

<a name="perioddelignepureabsolute"></a>

<details>
<summary>Absolute Betti groups and finite closed markings · <code>PeriodDelignePureAbsolute</code></summary>

[Lean source](../PeriodDelignePureAbsolute.lean)

`SharpPeriods.DelignePureAbsolute.verified` identifies the intrinsic relative filtration of a closed pair of pure schemes with the one constructed from a finite subset whenever the marking has finitely many complex points. This includes the empty marking.

The unmarked filtration on ordinary Betti cohomology inherits the prescribed integral polarization of the intrinsic scheme filtration if available. Projective spaces in all dimensions and the even and odd hyperelliptic models of [`PeriodPureHyperHodge`](curves.md#periodpurehyperhodge) supply this input unconditionally.

</details>

<a name="perioddelignedegreezero"></a>

<details>
<summary>Degree zero for arbitrary geometric pairs · <code>PeriodDeligneDegreeZero</code></summary>

[Lean source](../PeriodDeligneDegreeZero.lean)

Every actual degree-zero relative Betti system on a supported smooth base has a unique effective mixed structure concentrated in weights at most zero. Its algebraic variation, integral grade polarization and both boundary conditions are automatic. The proof uses the finite monodromy of degree-zero homology. The argument works for disconnected or singular total spaces and arbitrary closed markings.

The closed audit statement is `SharpPeriods.DeligneDegreeZero.verified`.

</details>

<a name="perioddeligneendpoints"></a>

<details>
<summary>Endpoint classes in relative Betti cohomology · <code>PeriodDeligneEndpoints</code></summary>

[Lean source](../PeriodDeligneEndpoints.lean)

In degree one the kernel of the restriction to absolute cohomology consists exactly of the endpoint differences of functions on the marked subset that are constant along paths there. This statement works for arbitrary marked subsets. When any two marked points can be joined in the ambient space, evaluation on all ordered pairs of marked points gives injective coordinates. These coordinates are independent of the choice of paths and send integral classes to integers. No connectedness assumption is needed for the kernel description.

The closed audit statement is `SharpPeriods.DeligneEndpoints.verified`.

</details>

## One frame for both filtrations

The [basis adapted to both flags](#perioddelignebiflag) starts on a single fiber. To obtain a [frame over a dense open](#perioddelignegeneric), supply a free Gauss–Manin model and the filtered comparison on each fiber. [Coherence](#perioddelignecoherence) describes the simultaneous steps where the frame determinant is invertible.

<a name="perioddelignebiflag"></a>

<details>
<summary>A basis adapted to weight and Hodge filtrations · <code>PeriodDeligneBiflag</code></summary>

[Lean source](../PeriodDeligneBiflag.lean)

`SharpPeriods.DeligneBiflag.verified` constructs one complex basis for an effective mixed Hodge structure with weights at most n. Assigning an integer weight and Hodge index to each basis element describes every joint step Wᵢ ∩ Fᵖ by a subset of this basis. The construction first treats pairs of nested filtrations over any field.

If a second effective structure admits a basis of the same rank whose elements belong to their designated joint steps, all steps are spanned by the designated elements there as well. This propagation uses the dimension identity, without requiring a rational map between the bases. The choice of basis need not be canonical or horizontal.

</details>

<a name="perioddelignedimension"></a>

<details>
<summary>Dimension identities for an effective mixed Hodge structure · <code>PeriodDeligneDimension</code></summary>

[Lean source](../PeriodDeligneDimension.lean)

`SharpPeriods.DeligneDimension.verified` proves, for Wₖ equal to the whole space V,

$$2\sum_{p=1}^k\dim F^p + \sum_{j=0}^{k-1}\dim W_j = k\dim V.$$

A corresponding identity on each Wₙ uses the intersections with the Hodge steps. The proof uses Hodge symmetry on each weight quotient. Equality of the total dimension and one-sided comparisons of all the indicated ranks force equality of every rank. The analogous conclusion for joint ranks follows from one-sided comparison at each fixed weight.

</details>

<a name="perioddelignelift"></a>

<details>
<summary>Specializing kernels over an uncountable field · <code>PeriodDeligneLift</code></summary>

[Lean source](../PeriodDeligneLift.lean)

`SharpPeriods.DeligneLift.verified` considers any module homomorphism over an integral domain. When its target is countably generated there is a countable list of nonzero ring elements with the following property. Modulo an ideal avoiding the list, every element of the specialized kernel lifts to the original kernel after multiplication by a scalar outside the ideal. That scalar is invertible at a field-valued point.

On an integral affine variety over an uncountable algebraically closed field a single point works simultaneously for countably many such homomorphisms and can avoid any prescribed countable list of additional nonzero functions. The proof clears a denominator for each finite span of generators. This gives a very general point, without asserting that all the kernel identities hold on a Zariski open.

</details>

<a name="perioddelignecountable"></a>

<details>
<summary>Relative cochains over the coordinate ring · <code>PeriodDeligneCountable</code></summary>

[Lean source](../PeriodDeligneCountable.lean)

`SharpPeriods.DeligneCountable.verified` proves countable generation over the base algebra of the full cochain module of any finite diagram of smooth relative affine algebras. It also identifies a tuple of ideal multiples, one in each form degree at each node, as a single element of the ideal times that full cochain module.

Finite type gives countable algebraic generation as a module, and differential forms on each smooth affine term vanish in high degrees. There is no properness assumption.

</details>

<a name="perioddelignespecialize"></a>

<details>
<summary>Cohomology defined by a support condition · <code>PeriodDeligneSpecialize</code></summary>

[Lean source](../PeriodDeligneSpecialize.lean)

`SharpPeriods.DeligneSpecialize.verified` treats arbitrary lists of cochain slots required to vanish. The resulting subspace of total cohomology is the set of classes with a representative satisfying those conditions. Ordinary Hodge truncation, simplicial support and joint truncations are examples. The family consists of a finite affine diagram smooth over an integral affine complex base.

At a single very general complex point, all these subspaces specialize onto the corresponding subspaces of the fiber in every degree, simultaneously for any countable collection of conditions. The specialization can use any presentation of the fiber with the correct ring quotient kernels. Such exactness holds for tensor base change. The argument lifts cocycles, then projects to the requested degree. Zariski openness of the conclusion requires more information about the fiber filtrations.

</details>

<a name="perioddeligneadapted"></a>

<details>
<summary>Generic algebraic basis of both filtrations · <code>PeriodDeligneAdapted</code></summary>

[Lean source](../PeriodDeligneAdapted.lean)

`SharpPeriods.DeligneAdapted.verified` starts with a free module over an integral complex algebra, nested submodules and a family of effective mixed Hodge structures. A fiber identification must carry the submodules into the proposed weight and Hodge steps. At points avoiding an arbitrary countable list of nonzero functions those inclusions must be equalities somewhere.

Under these hypotheses one matrix with coefficients in the original ring gives bases of all the fibers where its determinant does not vanish. A single pair of integer labels on its columns computes every intersection of weight and Hodge steps on that open. Each joint step is the image of the intersection of the two original algebraic submodules. The proof combines simultaneous lifting for the difference of two inclusions with propagation of an adapted basis by Hodge symmetry.

</details>

<a name="perioddelignegeneric"></a>

<details>
<summary>A generic geometric Hodge frame · <code>PeriodDeligneGeneric</code></summary>

[Lean source](../PeriodDeligneGeneric.lean)

`SharpPeriods.DeligneGeneric.verified` works on a finite affine diagram smooth over a smooth integral complex base. It uses a free Gauss–Manin model for a given degree and a mixed Hodge comparison on every fiber. The comparison must identify the Hodge step with the image of ordinary differential forms truncated in form degree and the weight step with the image of cochains truncated in outer level. The comparison uses actual integration after specializing the coordinate rings by quotient. The tensor product supplies the required algebraic fiber.

One algebraic change of frame, invertible on a dense principal open, describes both filtrations there. Integration of the intersection of the two relative steps gives their full intersection in every fiber on the open. Covariant derivatives of the columns preserve their weight and lower their Hodge index by at most one. The construction needs neither a prior base change assumption for filtered cohomology nor an assumption of local constancy of Hodge numbers. The geometric interpretation and opposition of the fiber filtrations remain inputs to this theorem.

</details>

<a name="perioddelignespread"></a>

<details>
<summary>A generic algebraic frame for the two geometric filtrations · <code>PeriodDeligneSpread</code></summary>

[Lean source](../PeriodDeligneSpread.lean)

`SharpPeriods.DeligneSpread.verified` starts with an affine domain of finite type over ℂ and a finite diagram with absolutely smooth affine terms. The input specifies fiberwise mixed Hodge structures identified via integration with the form-degree and simplicial-support filtrations. No canonical geometric filtration for general open varieties is postulated by this theorem.

There is a nonempty principal open such that every smaller nonempty principal open obtained by inverting a multiple has a Cartesian model with a free Gauss–Manin module and a single simultaneous frame for the two filtrations. The actual change on diagram homology identifies the integral lattice and both filtrations. `DeligneCoherence.Split` proves freeness of their intersections and double grades. `DeligneRelative` gives weight preservation and Griffiths transversality for every derivation.

The argument shrinks for relative smoothness, cohomological freeness and the determinant of the adapted frame. It clears the denominators of the successive restrictions. It makes no assertion about the discarded closed locus.

</details>

<a name="perioddelignebasis"></a>

<details>
<summary>The frame on the incoming Betti groups · <code>PeriodDeligneBasis</code></summary>

[Lean source](../PeriodDeligneBasis.lean)

`SharpPeriods.DeligneBasis.verified` converts a `DeligneSpread.Model` to a simultaneous algebraic frame on the restricted base. Its evaluated vectors give adapted bases of the original Betti inputs. Pullback of a class in the original relative de Rham diagram gives exactly its original integral evaluation. The Gauss–Manin derivative for every base derivation stays in the same weight and lowers the Hodge step by at most one.

</details>

<a name="perioddelignecoherence"></a>

<details>
<summary>Freeness of simultaneous steps and double grades · <code>PeriodDeligneCoherence</code></summary>

[Lean source](../PeriodDeligneCoherence.lean)

`SharpPeriods.DeligneCoherence.verified` applies to the algebraic families of `DeligneAdapted` once the determinant of the adapted frame is a unit. It gives a single algebraic basis for all weight and Hodge intersections. Membership is equivalent to the corresponding test in all fibers. The intersections and the quotients by the two adjacent smaller steps are free modules. The proof uses the submodules spanned by subsets of one basis.

</details>

## Smooth strata and the original fibers

For a smooth family of pairs satisfying the fiberwise purity hypotheses, [one stratification](#perioddelignestrata) works through a prescribed degree bound. [Base change](#perioddelignefiberchange) identifies the restricted fibers with the original pairs. The [filtered realization](#perioddelignerealizations) gives parallel weights and Griffiths transversality on each stratum.

<a name="perioddelignefamilies"></a>

<details>
<summary>Generic and stratified variation for scheme pairs · <code>PeriodDeligneFamilies</code></summary>

[Lean source](../PeriodDeligneFamilies.lean)

`SharpPeriods.DeligneFamilies.verified` uses any affine cover with regions for a closed scheme pair over a finite-type affine complex base. `PureAt` requires unmarked purity and form strictness on the ambient and marked scheme-theoretic fibers. The result uses their intrinsic relative mixed Hodge structures.

For smooth total spaces over an integral base, the dense-open result supplies simultaneous free frames for the weight and Hodge filtrations in a given degree. For a smooth family of pairs with quasi-compact ambient scheme the partition theorem works over arbitrary finite-type bases, including reducible or singular ones. One finite smooth stratification supports both topological transport and the algebraic bifiltration in every degree up to any fixed bound. The construction applies the dense-open argument after restricting to integral subvarieties. It does not prove constancy across boundaries of these strata.

</details>

<a name="perioddelignestrata"></a>

<details>
<summary>Intrinsic mixed variations on a finite partition · <code>PeriodDeligneStrata</code></summary>

[Lean source](../PeriodDeligneStrata.lean)

`SharpPeriods.DeligneStrata.verified` covers a separated smooth scheme family and a closed marked subscheme smooth over a finite-type affine complex base. Both schemes on each fiber must satisfy the absolute purity condition in `DeligneTerms`. The ambient scheme must be of finite type over the complex numbers. For any finite range of degrees, a single partition of the original base supplies smooth affine strata.

On each stratum `comparison` identifies the actual topological fiber pair with that of the original family. `mixed` transfers the canonical two filtrations and integral Betti lattice by this isomorphism. They are independent of the chosen frames and affine covers. In every regular perverse realization they satisfy the joint subbundle and transversality conditions, with parallel weights, simultaneously in every degree in the range. `Variation` states exactly these properties. Parallel graded polarizations and admissibility require additional arguments.

</details>

<a name="perioddelignerealizations"></a>

<details>
<summary>A filtered realization for smooth relative pairs · <code>PeriodDeligneRealizations</code></summary>

[Lean source](../PeriodDeligneRealizations.lean)

`SharpPeriods.DeligneRealizations.verified` constructs a single smooth algebraic stratification through any fixed cohomological degree for a separated smooth family with smooth closed marking over a finite-type affine complex base. The ambient total space is quasi-compact. Both constituent schemes of each fiber must satisfy `DeligneTerms.Pure`.

The theorem chooses the affine cover and all algebraic comparisons. Each stratum carries an arithmetic flat algebraic bundle with a derived de Rham comparison to relative Betti cohomology. One algebraic frame realizes both intrinsic filtrations of the original fibers by the actual scheme-theoretic base change. The theorem identifies the section class for **every** algebraic vector in the frame. The double grades are free, and differentiation preserves weight and satisfies Griffiths transversality. Neither a filtration on the family nor a comparison of generic and special flags is required as input.

This result concerns the restricted family on each stratum. It leaves boundary admissibility and general unmarked purity open.

</details>

<a name="perioddeligneclassical"></a>

<details>
<summary>Pure fibers and mixed marked families · <code>PeriodDeligneClassical</code></summary>

[Lean source](../PeriodDeligneClassical.lean)

`SharpPeriods.DeligneClassical.verified` removes the purity hypotheses in `DeligneRealizations` for fibers isomorphic to projective spaces, the smooth reciprocal hyperelliptic schemes of `PureHyperelliptic.Data` in arbitrary genus, and finite étale schemes. The projective and curve presentations may vary with the fiber. A finite étale marking automatically supplies eligible marked fibers.

For a separated smooth family of these pairs over a finite-type affine complex base, with quasi-compact ambient scheme, this gives the arithmetic direct images with their simultaneous geometric filtrations on a finite smooth stratification. For finite étale markings every weight grade on every original fiber also has an integral polarization. This last assertion is pointwise. It does not supply a single parallel choice of polarization over the stratum.

</details>

<a name="perioddelignefiberchange"></a>

<details>
<summary>Scheme base change computes Betti comparison · <code>PeriodDeligneFiberChange</code></summary>

[Lean source](../PeriodDeligneFiberChange.lean)

`DeligneFiberChange.verified` identifies the topological comparison of the relative pairs with the map on complex points induced by the scheme-theoretic isomorphism of the two fibers. The base morphism is arbitrary. The point and its image must define closed immersions, as holds on finite-type complex schemes. The theorem includes the equality that matches the chosen parameters. `iff_mem` identifies the two marked sets, and `paste` gives the associativity isomorphism for two successive base changes.

</details>

<a name="perioddelignefibermodels"></a>

<details>
<summary>Identification on a scheme-theoretic fiber · <code>PeriodDeligneFiberModels</code></summary>

[Lean source](../PeriodDeligneFiberModels.lean)

`SharpPeriods.DeligneFiberModels.verified` constructs the mixed Hodge input at a complex point of an affine base for a closed pair whose two fibers satisfy `DeligneTerms.Pure`. It uses the original pair of scheme-theoretic fibers. The two filtrations are exactly the intrinsic ones of `DelignePairs`.

The construction forms the inverse-image affine cover and proves that each associated base change is exact. The two augmentations to ordinary relative homology commute. Consequently the comparison is precisely the dual of the inverse of the ordinary transport-compatible homology identification, for any layout on the original family. It involves no chosen identification of abstract vector spaces.

</details>

<a name="perioddelignerelative"></a>

<details>
<summary>Support and form filtrations for the geometric connection · <code>PeriodDeligneRelative</code></summary>

[Lean source](../PeriodDeligneRelative.lean)

`SharpPeriods.DeligneRelative.verified` uses any finite relative affine diagram with an outer level on each node, nondecreasing on arrows and bounded by the total diagram level. In degree k the weight candidate Wᵢ is represented by cochains supported on outer levels at least k−i. The Hodge candidate Fᵖ starts in form degree p.

For a smooth relative diagram with a free Gauss–Manin frame, every derivation of the base preserves Wᵢ and carries Fᵖ into Fᵖ⁻¹. The proof lifts a cocycle to absolute forms and computes the connecting operator on representatives. It uses the transversality result for ordinary differential forms in [`PeriodPureForms`](curves.md#periodpureforms). Interpreting these candidates as a mixed Hodge structure further requires a geometric comparison on the fibers.

</details>

<a name="perioddelignetensor"></a>

<details>
<summary>Arbitrary quotient base change of relative forms · <code>PeriodDeligneTensor</code></summary>

[Lean source](../PeriodDeligneTensor.lean)

`SharpPeriods.DeligneTensor.verified` identifies the kernel of the map on each module of relative differential forms with the multiples of the kernel of the map on the base. The statement assumes smoothness of the algebra over the original base. It applies to the tensor product along every surjective change of base and to any presentation satisfying the same ring quotient property.

The proof descends the alternating relations on words and tests the kernel using finite projectivity of the smooth differential modules. It does not infer exactness on de Rham cohomology.

</details>

<a name="perioddeligneunpack"></a>

<details>
<summary>Regrouping differential forms and cochains · <code>PeriodDeligneUnpack</code></summary>

[Lean source](../PeriodDeligneUnpack.lean)

`SharpPeriods.DeligneUnpack.verified : Claims` compares the complex of absolute algebraic forms of a marked affine Čech diagram with a pair of ordinary affine Čech diagrams. A compatible map of coordinate rings at each intersection supplies the comparison. If the maps on nonredundant terms are bijective, the comparison on forms is an isomorphism and identifies all form-degree steps on cohomology. Strictness passes back to the marked Čech complex.

Ordinary and tame cochain pullbacks commute with integration. That assertion does not require bijectivity of the coordinate maps.

</details>

<a name="perioddelignesitechange"></a>

<details>
<summary>Compatibility with scalar extension · <code>PeriodDeligneSiteChange</code></summary>

[Lean source](../PeriodDeligneSiteChange.lean)

`SharpPeriods.DeligneSiteChange.verified` identifies the change on fiber cohomology with pullback of complex functionals on the actual diagram homology. The argument works at every character of the enlarged base algebra and retains the original fiber model and the same integral mixed Hodge structure. It assumes the fiber comparison and the two computations of its filtrations encoded by `DeligneGeneric.Input`.

</details>

<a name="perioddeligneimages"></a>

<details>
<summary>Agreement with the derived realization · <code>PeriodDeligneImages</code></summary>

[Lean source](../PeriodDeligneImages.lean)

`SharpPeriods.DeligneImages.verified` takes a simultaneous algebraic frame, a transport-compatible identification of the original diagram homology with ordinary scheme homology, and a smooth restricted base on which the ordinary pair supports homological transport. It constructs the arithmetic direct image in `GeometricPeriods.Image`. The comparison on a character is exactly the dual of scheme-theoretic base change, composed with the original comparison. Its value on every regular frame section is evaluation of the same vector in the original geometric input.

</details>

<a name="perioddelignevariation"></a>

<details>
<summary>Betti flags from algebraic frames · <code>PeriodDeligneVariation</code></summary>

[Lean source](../PeriodDeligneVariation.lean)

`SharpPeriods.DeligneVariation.verified` checks a frame criterion on a smooth scheme base with a given derived de Rham comparison. The images of global algebraic sections that are independent on every Betti fiber give an algebraic subbundle on the whole base. When its covariant derivatives land in a larger specified flag, every holomorphic section in a horizontal frame satisfies the same derivative bound along every holomorphic probe. For an invariant algebraic subbundle the Betti subspaces are parallel.

The proof first generates local sections by restriction and scalar multiplication. It then uses independent columns to lift holomorphic germs to coefficients, applies the Leibniz rule, and uses the correspondence with preserved subbundles. This group takes the algebraic sections as input.

</details>

<a name="perioddelignesteps"></a>

<details>
<summary>The two filtrations on a smooth geometric stratum · <code>PeriodDeligneSteps</code></summary>

[Lean source](../PeriodDeligneSteps.lean)

`SharpPeriods.DeligneSteps.verified` supplies algebraic subbundles for every joint step of the original filtrations and Griffiths transversality at every point of the chosen stratum. Weight is preserved and Hodge degree drops by at most one. The Betti weights are parallel. For every monotone reindexing of the weights, `conditions` gives the conditions required of the two flags in `MixedFlags`.

The inputs are an adapted diagram frame, the homology and path comparison with the scheme pair, and support for the Betti local system on the stratum. The [stratification results](#perioddelignefamilies) construct these inputs for the pure-fiber pairs they cover. The proof uses the framed Gauss–Manin operator for the whole joint step, including on smaller affine opens, and the unique comparison isomorphism to transport the result to every regular perverse realization, with arbitrary shift. Existence of parallel graded polarizations and behavior at the boundary are separate questions.

</details>

## Integral polarizations on weight quotients

First check [polarizability of a single grade](#perioddelignegradedpolarization). Rational morphisms allow one to pass integral polarizations to [subobjects and quotients](#perioddelignegradedmap) and to [finite products](#perioddeligneproductgrades). Parallel transport of these forms in a family is a separate condition.

<a name="perioddelignegradedpolarization"></a>

<details>
<summary>Polarizing a weight quotient · <code>PeriodDeligneGradedPolarization</code></summary>

[Lean source](../PeriodDeligneGradedPolarization.lean)

`SharpPeriods.DeligneGradedPolarization.verified` proves that an effective mixed Hodge structure on a full lattice has integrally polarizable weight zero. For any nonnegative weight k it also gives a criterion using a rational restriction to a polarized pure space. On Wₖ the restriction must preserve the Hodge steps and have precisely Wₖ₋₁ as its kernel. The pairing on the weight quotient is then a positive integer multiple of the restricted pairing.

The structure and pairing are on the actual quotient and the lattice induced there. Integral unimodularity is not required.

</details>

<a name="perioddelignelayers"></a>

<details>
<summary>Polarized integral weight quotients · <code>PeriodDeligneLayers</code></summary>

[Lean source](../PeriodDeligneLayers.lean)

`SharpPeriods.DeligneLayers.verified` constructs a uniformly indexed polarization on each polarizable grade of an effective mixed structure. It also transports the polarization along any isomorphism preserving the lattice and both flags. The induced form has exactly the original values on corresponding pairs of vectors. The quotient lattice consists of the images of integral vectors in the high step. The membership and rationality lemmas identify the full inverse image of each induced Hodge step and extend exact integral values to the rational span.

</details>

<a name="perioddelignedepth"></a>

<details>
<summary>Normalizing the index range of a polarization · <code>PeriodDeligneDepth</code></summary>

[Lean source](../PeriodDeligneDepth.lean)

`SharpPeriods.DeligneDepth.verified` takes a polarized pure integral Hodge structure of nonnegative weight `k` whose decreasing filtration vanishes above `k`. It gives a polarization of depth `k` and shift zero with exactly the same bilinear form, real structure, and filtration. The new components are the intrinsic intersections at complementary indices. Hodge opposition excludes every nonzero component outside the new index range. This permits pointwise constructions with different original depths to use a single index range over a whole family.

</details>

<a name="perioddeligneequations"></a>

<details>
<summary>Linear equations defined over a lattice · <code>PeriodDeligneEquations</code></summary>

[Lean source](../PeriodDeligneEquations.lean)

`SharpPeriods.DeligneEquations.verified` solves a family of linear constraints with rational lattice coefficients and rational right-hand sides whenever it has a complex solution. The solution can be chosen in the rational span of the lattice. The result allows infinitely many equations and arbitrary full lattices. It also proves rationality of kernels and a lifting theorem with homogeneous side conditions.

</details>

<a name="perioddelignetransport"></a>

<details>
<summary>Transport of mixed Hodge structures · <code>PeriodDeligneTransport</code></summary>

[Lean source](../PeriodDeligneTransport.lean)

`SharpPeriods.DeligneTransport.verified` gives the unique mixed Hodge structure transported by a linear equivalence respecting the two rational lattices. Its steps are inverse images of the given Hodge and weight steps. The construction proves opposition with the complex conjugation of the receiving lattice. It preserves the condition of being mixed Tate.

`onPair` applies this to any map of topological pairs inducing an integral homology isomorphism in the given degree. The lattice is that of integral relative Betti classes. The theorem `common` compares two structures on the same cohomology if they map by the same injective morphism to a third. This criterion uses mixed Hodge strictness.

</details>

<a name="perioddeligneeffective"></a>

<details>
<summary>Quotients by weight zero · <code>PeriodDeligneEffective</code></summary>

[Lean source](../PeriodDeligneEffective.lean)

`SharpPeriods.DeligneEffective.verified : Claims` proves that a surjective integral lattice map out of an effective mixed Hodge structure induces a unique mixed structure on the target when its kernel lies in weight zero. Effectivity here means W₋₁ = 0 and F⁰ is the whole space. The filtrations are their direct images. No splitting of the original structure is needed.

</details>

<a name="perioddelignepolarizedsub"></a>

<details>
<summary>Inheriting integral polarizations on substructures · <code>PeriodDelignePolarizedSub</code></summary>

[Lean source](../PeriodDelignePolarizedSub.lean)

`SharpPeriods.DelignePolarizedSub.verified` considers a complex-linear injection defined over the rational spans of two full lattices. Assume the target has a prescribed integral polarized Hodge structure and the source filtration is opposed to its conjugate at the same weight. If the injection preserves this filtration, each source step is precisely the inverse image of the target step.

The source inherits an integral polarization. Its bilinear form is a positive integer multiple of the restriction of the given one. The integer clears denominators simultaneously on the whole lattice. The resulting depth and shift are unchanged. This result needs neither an integral inverse to the injection nor a direct-sum decomposition of the lattices.

</details>

<a name="perioddeligneorthocomplement"></a>

<details>
<summary>Integral polarization of Hodge quotients · <code>PeriodDeligneOrthocomplement</code></summary>

[Lean source](../PeriodDeligneOrthocomplement.lean)

`SharpPeriods.DeligneOrthocomplement.verified` proves that the kernel of a rational, filtered map from an integrally polarized pure structure to an opposed structure of the same weight has a rational orthogonal complement. For a surjection the target has an integral polarization obtained from the unique orthogonal lift, multiplied by a positive integer. The theorem retains the original depth, shift and bilinear pairing formula. It makes no unimodularity assertion.

</details>

<a name="perioddelignegradedmap"></a>

<details>
<summary>Integral polarizations on mixed subobjects and quotients · <code>PeriodDeligneGradedMap</code></summary>

[Lean source](../PeriodDeligneGradedMap.lean)

A morphism of rational mixed structures is strict on the weight filtration. The induced maps on weight subquotients consequently retain injectivity or surjectivity. For effective structures an integral polarization descends to the target of a surjection. On the orthogonal complement of the kernel it is a nonzero scalar multiple of the source polarization. For injections the source inherits a polarization by restriction and rescaling. The construction allows rational maps that are not lattice-preserving.

The closed audit statement is `SharpPeriods.DeligneGradedMap.verified`.

</details>

<a name="perioddelignepolarizedsum"></a>

<details>
<summary>Sum of integral polarizations · <code>PeriodDelignePolarizedSum</code></summary>

[Lean source](../PeriodDelignePolarizedSum.lean)

`SharpPeriods.DelignePolarizedSum.verified` proves `Claims`. For an effective pure opposed filtration, a finite family of jointly injective real linear comparisons to polarized structures of the same weight gives an integral polarization if they respect graded pieces and their forms take integral values on the source lattice. The proof constructs the Hodge decomposition and evaluates the form as the sum of pullbacks.

</details>

<a name="perioddelignemixedproduct"></a>

<details>
<summary>Finite integral products of mixed structures · <code>PeriodDeligneMixedProduct</code></summary>

[Lean source](../PeriodDeligneMixedProduct.lean)

`SharpPeriods.DeligneMixedProduct.verified` proves `Claims`. Given an isomorphism to a finite product identifying the full lattice with the product lattice, there is exactly one mixed Hodge structure making all the projections morphisms. Both filtrations are computed componentwise. This includes the empty product.

</details>

<a name="perioddeligneproductgrades"></a>

<details>
<summary>Graded polarizations of integral products · <code>PeriodDeligneProductGrades</code></summary>

[Lean source](../PeriodDeligneProductGrades.lean)

`SharpPeriods.DeligneProductGrades.verified` proves `Claims`. Effective graded-polarizable structures on all factors give a graded-polarizable product. The weight-quotient maps jointly detect zero and the polarization on each quotient is an integral sum of pullbacks. The intermediate layer construction allows more general families of jointly injective integral maps of graded pieces.

</details>

## Keeping polarizations parallel

When transport preserves integral polarizations up to a scalar, [primitive normalization](#perioddeligneproportional) gives parallel integral forms. In relative degree one, look separately at the [endpoint polarization](#perioddeligneendpointsform) in weight zero and the [cup product](#perioddelignecupline) on the weight-one quotient.

<a name="perioddelignesystems"></a>

<details>
<summary>From the intrinsic two filtrations to a filtered left differential module · <code>PeriodDeligneSystems</code></summary>

[Lean source](../PeriodDeligneSystems.lean)

`SharpPeriods.DeligneSystems.verified` reduces the polarized realization problem for a geometric variation to invariance of its graded integral forms under actual Betti transport. The weights can be any consecutive interval containing the structure. The Hodge steps, weights, grade indices, and shifts of the resulting `MixedFlags.System` are specified. That same system is accepted for every regular shifted realization. When every weight step is zero or full, the theorem also gives both boundary conditions on every meromorphic disc.

The graded forms must polarize the induced filtrations. The theorem proves the equivalence of local constancy in horizontal frames and invariance along every path in the scheme base. Pointwise polarizability gives the forms and leaves the path condition to check. The hypotheses on the two flags are those of `DeligneStrata.Variation`.

</details>

<a name="perioddeligneintegralsystem"></a>

<details>
<summary>Realized systems and integral polarization · <code>PeriodDeligneIntegralSystem</code></summary>

[Lean source](../PeriodDeligneIntegralSystem.lean)

For an effective geometric variation indexed at successive nonnegative weights, the existence of an identified rational graded system is equivalent to exhaustion over that interval together with parallel lines of integral forms. This proof recovers primitive integral polarizations from the rational system. Their bilinear pairings are invariant under transport on every path, including loops.

The closed audit statement is `SharpPeriods.DeligneIntegralSystem.verified`.

</details>

<a name="perioddeligneproportional"></a>

<details>
<summary>Parallel polarizations from a line of forms · <code>PeriodDeligneProportional</code></summary>

[Lean source](../PeriodDeligneProportional.lean)

`SharpPeriods.DeligneProportional.verified` constructs a filtered left-module realization of the specified geometric mixed variation whenever the pointwise integral polarizations are preserved up to nonzero complex scalar under Betti transport. Their primitive positive normalizations are integral and parallel. The proof combines lattice minimality and the geometric Hodge positivity argument. No fixed normalization or analyticity of the given polarizations is required.

In particular, if the grades are polarizable and each has rank at most one, or rank two in odd weight, the transport condition follows automatically. The lemma `factors` also covers forms obtained by contracting one common operation taking values in a space of dimension at most one.

</details>

<a name="perioddeligneminimal"></a>

<details>
<summary>Primitive integral forms on a prescribed ray · <code>PeriodDeligneMinimal</code></summary>

[Lean source](../PeriodDeligneMinimal.lean)

`SharpPeriods.DeligneMinimal.verified` proves that an integral polarization can be rescaled by a positive real scalar to a smallest integral form on its ray. The proof uses the least positive size of the evaluation on one fixed pair of lattice vectors. It treats the zero space separately. Under any lattice isomorphism, two such minimal integral forms that are complex proportional agree up to sign. The normalization preserves the Hodge decomposition. Minimality makes no claim of unimodularity.

</details>

<a name="perioddeligneorientation"></a>

<details>
<summary>Resolving orientation by Hodge positivity · <code>PeriodDeligneOrientation</code></summary>

[Lean source](../PeriodDeligneOrientation.lean)

`SharpPeriods.DeligneOrientation.verified` proves that graded integral polarizations on a geometric variation are parallel if they are preserved up to sign along paths. Its stronger local criterion only asks for this sign ambiguity along some short paths in each neighborhood. It then gives exact preservation along every path and the accepted filtered left-module realization with the prescribed flags.

For each nonzero grade the argument chooses the highest nonzero Hodge component. The next step remains zero locally by constant ranks of the joint algebraic subbundles. An algebraic section lifts a nonzero vector in the component. Its values vary continuously in a horizontal frame. Transporting it back preserves strict positivity for the fixed initial form nearby, so the negative sign would contradict positivity in the new fiber. The argument uses no continuity assumption on the chosen polarizations.

</details>

<a name="perioddeligneendpointsform"></a>

<details>
<summary>Integral polarization of the endpoint classes · <code>PeriodDeligneEndpointsForm</code></summary>

[Lean source](../PeriodDeligneEndpointsForm.lean)

Suppose the weight-zero space in effective relative degree-one cohomology is precisely the kernel of restriction to absolute cohomology. When the marked subset is finite and its points can be joined in the ambient space, its ordered pairs give canonical coordinates on the bottom grade. Their dot product is a positive integral polarization with the prescribed filtration and conjugation. The computation uses the relative integral Betti lattice.

The closed audit statement is `SharpPeriods.DeligneEndpointsForm.verified`.

</details>

<a name="perioddelignerelativecup"></a>

<details>
<summary>Cup pairings under relative Betti transport · <code>PeriodDeligneRelativeCup</code></summary>

[Lean source](../PeriodDeligneRelativeCup.lean)

`SharpPeriods.DeligneRelativeCup.verified` proves that absolute degree-one cup products after forgetting relative conditions have simultaneous relative degree-two lifts along any path in a stable scheme pair. The lifts on the two fibers correspond under the actual transport in degree two.

The proof represents relative classes by closed singular cochains vanishing on the marked simplices. Their Alexander–Whitney product still vanishes there and defines a relative class. Along a path both factors lift to the total pair over the path, so the product restricts to corresponding relative classes on the two fibers. This formulation only requires stability of the relative Betti system. It concerns existence of compatible lifts and does not assert their uniqueness.

</details>

<a name="perioddelignecupline"></a>

<details>
<summary>The transported line of cup polarizations · <code>PeriodDeligneCupLine</code></summary>

[Lean source](../PeriodDeligneCupLine.lean)

`SharpPeriods.DeligneCupLine.verified` gives a contraction of the relative cup product as a polarization of the weight-one grade when forgetting marks gives a map of mixed structures with kernel the weight-zero step and an absolute cup polarization. In the scheme variation the resulting line of forms is automatically preserved by transport if relative degree two has rank at most one. Supplying also a parallel line of forms in weight zero then gives an accepted system in degree one.

The proof works with actual relative singular cohomology. Compatible cup lifts along each path make the two endpoint forms factor through the same operation on the quotient. The integral normalization and positivity arguments turn proportionality into parallelism. The construction is also preserved by isomorphisms of the underlying pairs respecting the two filtrations.

</details>

<a name="perioddeligneprofiles"></a>

<details>
<summary>Geometric inputs for parallel cup polarizations · <code>PeriodDeligneProfiles</code></summary>

[Lean source](../PeriodDeligneProfiles.lean)

`SharpPeriods.DeligneProfiles.verified` constructs the absolute cup-polarization and rank data on projective spaces, reciprocal hyperelliptic curves, smooth plane curves, and smooth projective monic models, including schemes isomorphic to one of these. These statements impose no condition on a chosen basis of Betti cohomology. The proof transports the integral Riemann form of a proper curve to the intrinsic absolute Hodge filtration.

The `Profile` records purity, integral polarizability in every degree, a contraction of the absolute cup product in degree one, and rank at most one outside degree one. For any finite set of marks the relative weight-one grade has a contracted polarization, and the same rank bounds hold outside degree one. The upper grade uses the exact kernel of forgetting marks. The remaining grade describes endpoint differences.

</details>

## Passing a variation through a map

Check the [map on the original and restricted fibers](#perioddelignefamilymap) first. The [subquotient theorem](#perioddelignesubquotient) uses a horizontal map that respects the rational mixed structures on every fiber. The receiving degree must be at least the comparison degree. [Transport of graded forms](#perioddelignegradedimage) addresses the polarization condition.

<a name="perioddelignearrows"></a>

<details>
<summary>Arrows of algebraic families · <code>PeriodDeligneArrows</code></summary>

[Lean source](../PeriodDeligneArrows.lean)

A morphism over the affine base preserving the marked sets on complex points determines a continuous arrow of pairs. Its action on each geometric fiber agrees with that of the induced scheme morphism. Finiteness, uniqueness of lifts away from the marking and equality of the marking with the full inverse image pass to the fibers. The special case of adding a closed marked locus gives the exact relative restriction map.

The closed audit statement is `SharpPeriods.DeligneArrows.verified`.

</details>

<a name="perioddelignefamilymap"></a>

<details>
<summary>Original and restricted fibers under a geometric arrow · <code>PeriodDeligneFamilyMap</code></summary>

[Lean source](../PeriodDeligneFamilyMap.lean)

Two finite-type scheme pairs over an affine complex base may carry pointwise mixed structures on their original relative cohomology. A continuous map on the total spaces respecting the projections and the markings induces a horizontal map on every smooth base change supported for both pairs. The exact formula compares the rebased map with the pullback between the original fibers, using the scheme fiber isomorphisms.

When the original fiber pullbacks are injective or surjective morphisms of mixed structures, graded polarizability, algebraic variation and admissibility transfer on the whole restricted base. The conclusion makes no assertion about variation outside that base.

The closed audit statement is `SharpPeriods.DeligneFamilyMap.verified`.

</details>

<a name="perioddelignemorphism"></a>

<details>
<summary>Horizontal images of algebraic flags · <code>PeriodDeligneMorphism</code></summary>

[Lean source](../PeriodDeligneMorphism.lean)

An arbitrary flat map between the actual Betti fibers of two scheme pairs on the same smooth base has a unique horizontal algebraic realization. For a source flag generated by algebraic sections, constant rank of its image gives local lifts of every image section. Consequently Griffiths transversality descends to the images whenever the two corresponding ranks are locally constant. Parallelism of a weight step needs no rank assumption.

The closed audit statement is `SharpPeriods.DeligneMorphism.verified`.

</details>

<a name="perioddeligneinjection"></a>

<details>
<summary>Inverse images of algebraic flags · <code>PeriodDeligneInjection</code></summary>

[Lean source](../PeriodDeligneInjection.lean)

Under an injective flat map of Betti systems, algebraic subbundles pull back to algebraic subbundles whenever their inverse images have locally constant rank. The proof lifts sections through the horizontal algebraic map on the whole bundle. Inverse images of stepwise transverse filtrations are transverse.

The closed audit statement is `SharpPeriods.DeligneInjection.verified`.

</details>

<a name="perioddelignesubflags"></a>

<details>
<summary>Algebraic flags of a mixed subvariation · <code>PeriodDeligneSubflags</code></summary>

[Lean source](../PeriodDeligneSubflags.lean)

A pointwise rational mixed system embedded by a horizontal map in a variation inherits algebraic transverse flags on the whole base. The cohomological degree of the embedded system may be at least that of the comparison. Upper semicontinuity of the ranks of intersections, parallelism of the weights and Hodge symmetry imply Zariski-local constant rank. The result is independent of the regular algebraic realizations used.

The closed audit statement is `SharpPeriods.DeligneSubflags.verified`.

</details>

<a name="perioddelignedescentflags"></a>

<details>
<summary>Descent of the variation on the whole base · <code>PeriodDeligneDescentFlags</code></summary>

[Lean source](../PeriodDeligneDescentFlags.lean)

A flat surjection between Betti cohomology systems takes an effective variation to a variation on the target whenever it is a rational morphism of the given mixed structures in every fiber and the target degree is at least the source degree. No further shrinking is needed. Strictness identifies all joint weight and Hodge steps with the images of the source steps. Generation, parallelism of weights and Hodge symmetry force constant rank. The connection satisfies Griffiths transversality on the descended flags.

This group assumes the target mixed structures exist pointwise. The algebraicity and variation of their filtrations are conclusions.

The closed audit statement is `SharpPeriods.DeligneDescentFlags.verified`.

</details>

<a name="perioddelignesubquotient"></a>

<details>
<summary>Subobjects and quotients on a whole smooth base · <code>PeriodDeligneSubquotient</code></summary>

[Lean source](../PeriodDeligneSubquotient.lean)

For two actual scheme pairs over the same smooth base, take a horizontal map of Betti systems that is a morphism of the pointwise rational mixed structures. If the map is injective, the source inherits the transverse variation, parallel grade polarizations and both admissibility conditions from the target. If surjective, the target inherits them from the source. Both assertions also hold for graded-polarized variations with no boundary hypothesis. The receiving degree must be at least the comparison degree.

The assertions construct the missing algebraic variation and graded polarizations. The receiving fiberwise mixed structures are inputs. Boundary inheritance uses `SaitoSubvariation` after identifying the original filtration in every integer weight. The chosen interval of weights is preserved and the conclusions hold for every regular realization and every shift.

The closed audit statement is `SharpPeriods.DeligneSubquotient.verified`.

</details>

<a name="perioddelignegradedimage"></a>

<details>
<summary>Parallel graded forms on subobjects and quotients · <code>PeriodDeligneGradedImage</code></summary>

[Lean source](../PeriodDeligneGradedImage.lean)

A flat rational morphism between effective mixed variations induces a map of the graded Betti fibers commuting with actual path transport. A parallel line of integral polarizations descends under surjections and restricts under injections. The theorem uses primitive integral normalization to obtain a parallel polarization. The weights, Hodge steps and indexing are retained. This statement assumes that both variations have already been constructed.

The closed audit statement is `SharpPeriods.DeligneGradedImage.verified`.

</details>

<a name="perioddeligneascent"></a>

<details>
<summary>Pullback of admissibility for rational comparison maps · <code>PeriodDeligneAscent</code></summary>

[Lean source](../PeriodDeligneAscent.lean)

`SharpPeriods.DeligneAscent.verified` proves `Claims`. If the geometric comparison identifies the integral structures up to rational span and respects the two mixed filtrations, admissibility pulls back on the whole smooth base. The proof keeps the actual interval of weights and tests all regular realizations.

</details>

## Marked lines and rational curves

On a punctured line with a nonempty finite set of marks away from the punctures, the [logarithmic differentials](#perioddelignelinehodge) give the first Hodge step. Try the [splitting test](#perioddelignelineextension) on the multiplicative group with marks 1 and 2, then with marks 1 and −1. For an integral affine rational curve, start with the [finite presentation by a punctured line](#perioddelignerationalexistence).

<a name="perioddelignekummer"></a>

<details>
<summary>Algebraic forms on a marked punctured line · <code>PeriodDeligneKummer</code></summary>

[Lean source](../PeriodDeligneKummer.lean) · [Supporting files](../PeriodDeligneKummer/)

`SharpPeriods.DeligneKummer.verified` proves `Claims`. The ambient algebra is the polynomial algebra in one variable localized at the product of the finite puncture factors. Distinct punctures, distinct marks and incidence avoidance are expressed by invertibility of all relevant differences in the coefficient ring. This allows all points to move over a base. The point at infinity is also absent. There is at least one mark, and there may be no finite punctures.

The proof gives an integral partial fraction basis, surjectivity of the evaluation on the ordered marks and a universal formula for relative derivations. For complex coefficient algebras, residues are exactly the obstruction to integrating a regular one-form algebraically. `Marks.frame` identifies the quotient of pairs of a scalar differential and marked values by the simultaneous derivative and evaluation map. Its generators are the negative indicator functions of the noninitial marks and the simple logarithmic poles with zero marked values. This quotient computation by itself does not identify a Hodge filtration or assert a comparison with singular homology.

</details>

<a name="perioddeligneline"></a>

<details>
<summary>Relative Gauss–Manin on marked punctured lines · <code>PeriodDeligneLine</code></summary>

[Lean source](../PeriodDeligneLine.lean) · [Supporting files](../PeriodDeligneLine/)

`SharpPeriods.DeligneLine.verified` proves `Claims`. For the moving punctures and marks of [`PeriodDeligneKummer`](#perioddelignekummer), `D M` is the two-node diagram of algebras whose arrow is evaluation on the ordered marks. Both algebras are smooth over the given complex base ring. Relative Kähler cohomology vanishes outside degree one. In degree one `frame M` and `basis M` are defined over the base itself.

With any algebraic differential coordinate frame on the base, `matrix` computes the Gauss–Manin operator on that basis. The negative noninitial indicators at the marks are horizontal. Differentiating the logarithmic class of the pole at $a_i$ gives a linear combination of those indicators, with coefficient
$\mathrm{d}\log ((b_{j+1}-a_i)/(b_0-a_i))$
for indicator $j$. The sign follows from the signed exterior operator on the marked row. The proof uses the closed absolute logarithmic differential, its restrictions to the marks and an absolute cochain witness for the connection. The submersion hypothesis of the operator is supplied by `Rings.smooth` using `sm`.

No shrinking of the base is required. The calculation gives the algebraic connection and its frame. It makes no assertion here about limits at collisions of points or about comparison of Hodge structures for higher-dimensional pairs.

</details>

<a name="perioddelignelinebase"></a>

<details>
<summary>Moving punctures and marks · <code>PeriodDeligneLineBase</code></summary>

[Lean source](../PeriodDeligneLineBase.lean) · [Supporting files](../PeriodDeligneLineBase/)

`SharpPeriods.DeligneLineBase.verified` proves `Claims`. Any homomorphism of complex base algebras gives a morphism of the two-node algebraic diagrams. Their complex points satisfy the Cartesian lifting and uniqueness property for arbitrary continuously parametrized families. Relative degree-one cohomology pulls back in the computed frame by applying the homomorphism coordinatewise.

For every complex point of a finite-type base, `betti` identifies the diagram fiber with the ordinary relative singular homology of the specialized marked line. `period` computes the integral of any relative algebraic class on every cycle by evaluating its frame coefficients and using the intrinsic endpoint and pole periods. The theorem works over the full configuration base, with the same disjointness requirements as [`PeriodDeligneKummer`](#perioddelignekummer).

</details>

<a name="perioddelignelinebetti"></a>

<details>
<summary>Relative Betti comparison for a marked punctured line · <code>PeriodDeligneLineBetti</code></summary>

[Lean source](../PeriodDeligneLineBetti.lean) · [Supporting files](../PeriodDeligneLineBetti/)

`SharpPeriods.DeligneLineBetti.verified` proves `Claims`. The elementary two-node diagram with one inclusion computes ordinary relative singular homology in all degrees when that inclusion is a topological embedding. The proof works directly on chains and includes the signs at the marks.

For the complex specialization of the moving configuration, the map evaluating the coordinate is a homeomorphism from the complex points of the affine algebra to the punctured complex plane. The marked characters map precisely to the prescribed marked points. `resolution` gives the geometric augmentation, `perfect` composes its dual with the smooth affine diagram integration isomorphism and `comparison` transports the free degree-one frame. The integral lattice is full and the other cohomology groups vanish. All punctures and marks are ordered, pairwise distinct and disjoint, with infinity removed and at least one mark. These results apply to the whole pair with no restriction to a dense open.

</details>

<a name="perioddelignelinelog"></a>

<details>
<summary>Intrinsic logarithmic forms · <code>PeriodDeligneLineLog</code></summary>

[Lean source](../PeriodDeligneLineLog.lean)

`SharpPeriods.DeligneLineLog.verified` proves `Claims`. For the affine coordinate $t$ and $n$ finite deleted points, the logarithmic one-forms on the marked punctured projective line are described by a proper numerator and the squarefree product of the finite puncture factors in the denominator. The numerator degree restriction gives the simple-pole condition at infinity. The proof identifies these forms with the span of the logarithmic differentials of the puncture factors. The inverse numerator calculation works over arbitrary commutative rings with pairwise invertible puncture differences.

Over an algebraically closed field the units of the algebra are generated by the puncture factors and invertible constants. Consequently the logarithmic step is the span of the logarithmic differentials of all units. Pullback by every regular algebraic map of punctured lines preserves it. This description is independent of which puncture is sent to infinity and of the numbering of the punctures.

</details>

<a name="perioddelignelineperiods"></a>

<details>
<summary>The relative periods of a punctured line · <code>PeriodDeligneLinePeriods</code></summary>

[Lean source](../PeriodDeligneLinePeriods.lean) · [Supporting files](../PeriodDeligneLinePeriods/)

`SharpPeriods.DeligneLinePeriods.verified` proves `Claims`. Algebraic integration of the logarithmic differential of a regular unit on a tame arc equals its continuous logarithmic increment. This works in any given affine presentation, including singular affine spaces. It uses ordinary path lifting and the integral formula on a semialgebraic parametrization.

For the marked punctured line, `pole` and `mark` identify the affine de Rham comparison with the two intrinsic continuous path classes. Their values are the logarithmic increment of the coordinate minus the pole and the terminal minus initial value of the noninitial mark indicator. `criterion` passes from equality on tame simplices to equality on all ordinary singular cycles. `expands` computes every comparison class, and `independent` removes dependence on the choice of affine presentation in all degrees.

</details>

<a name="perioddelignelinehodge"></a>

<details>
<summary>The mixed Hodge structure of a punctured line relative to marked points · <code>PeriodDeligneLineHodge</code></summary>

[Lean source](../PeriodDeligneLineHodge.lean) · [Supporting files](../PeriodDeligneLineHodge/)

The closed theorem `SharpPeriods.DeligneLineHodge.verified` treats distinct finite punctures and a nonempty finite set of distinct marks avoiding the punctures. The compactification also has a puncture at infinity. The underlying cohomology and integral lattice are those of the ordinary topological pair, in degree one.

* `weight_eq` identifies weight zero with the classes from functions on the marks. By `loops` this is the annihilator of every absolute loop.
* `simple` identifies the first Hodge step with integrated one-forms having at most simple poles at the punctures including infinity, with zero relative component. This description uses any finite algebraic presentation. By `units` it is also the span of the path integrals of logarithmic differentials of all regular units.
* `mixed`, `graded` and `polarized` give the mixed structure, types (0,0) and (1,1), and integral polarizability of the grades.
* `natural` applies to every map of pairs induced by a regular map of the open curves. Strictness follows by the general mixed Hodge morphism theorem. `identifies` gives equality of both filtrations under any such isomorphism.

The simple-pole and endpoint descriptions give these steps directly on the original pair. They do not assert that the complex complement splits the extension over the rationals, or identify a general Saito direct image.

</details>

<a name="perioddelignetate"></a>

<details>
<summary>The mixed Tate criterion · <code>PeriodDeligneTate</code></summary>

[Lean source](../PeriodDeligneTate.lean)

`SharpPeriods.DeligneTate.verified` proves `Claims`. A bounded rational weight filtration with zero odd graded pieces, paired with a decreasing Hodge filtration, defines a mixed Tate structure if the Hodge step at each integer $p$ complements the weight step at $2p-1$. The construction deduces opposition for conjugation in the given integral lattice and the exact Hodge types on every grade. The converse follows from the graded Hodge types. Projection identifies the intersection of the steps at $p$ and $2p$ with the whole weight grade at $2p$.

For extensions with weights zero and two this gives `mixed` from one rational subspace and a complex complement. These intersections define a complex splitting. There is no rational splitting requirement.

</details>

<a name="perioddelignelineextension"></a>

<details>
<summary>Exact splitting criterion for marked rational curves · <code>PeriodDeligneLineExtension</code></summary>

[Lean source](../PeriodDeligneLineExtension.lean)

`SharpPeriods.DeligneLineExtension.verified` characterizes the rational splitting of the mixed structure in [`PeriodDeligneLineHodge`](#perioddelignelinehodge). Splitting means that weight zero has a rational complementary subspace contained in the first Hodge step. Thus the condition tests the actual integral Betti lattice.

For every puncture a and marked point b the ratio of b − a to b₀ − a must be a root of unity, where b₀ is the first mark. This condition is necessary and sufficient. The proof uses the integral path basis, normalizes each logarithmic class to have integral loop periods, then tests the remaining path periods by rational linear projections. It gives a nonsplit example on the multiplicative group with marks 1 and 2, and a split example with marks 1 and −1.

The result treats rational splitting on individual fibers. It does not impose a choice of logarithm on any parameter space.

</details>

<a name="perioddelignepinchedcurves"></a>

<details>
<summary>Singular rational curves obtained by identifying marked points · <code>PeriodDelignePinchedCurves</code></summary>

[Lean source](../PeriodDelignePinchedCurves.lean)

Take a punctured affine line and a nonempty list of distinct marks. Assign an arbitrary label to each mark. The coordinate ring consists of the regular functions agreeing at marks with the same label. The subscheme of the images of the marks is defined by the common kernel of their evaluations.

`SharpPeriods.DelignePinchedCurves.verified` proves finite type, identifies which marks coincide, and supplies the canonical mixed Tate structure on the ordinary relative degree-one cohomology. The rational normalization and comparison follow from interpolation and the conductor calculation. Each identification of two different marks obstructs formal smoothness. The obstruction lifts a tangent vector from one branch using projectivity of differentials and derives a contradiction by differentiating a cubic relation on the other branch.

`glued` pinches 1 and 2 on the multiplicative group. This singular scheme has a nonsplit mixed structure on its degree-one cohomology relative to the image of the marks. The nonsplitting concerns the rational lattice of the original pair.

</details>

<a name="perioddelignerationalexistence"></a>

<details>
<summary>Rational affine curves from their function field · <code>PeriodDeligneRationalExistence</code></summary>

[Lean source](../PeriodDeligneRationalExistence.lean) · [Supporting files](../PeriodDeligneRationalExistence/)

`SharpPeriods.DeligneRationalExistence.verified` applies to a finite-type complex domain R. It proves that an isomorphism of its fraction field with the one-variable rational function field is equivalent to the existence of a finite birational presentation by a punctured affine line. No normalization, coordinate, pole list or compactification is required as input.

A nonconstant element either is polynomial or has a finite pole. In the latter case the proof translates the pole to zero and reverses the parameter. Reversal of the polynomial equation gives an integral parameter. The remaining punctures are the denominator roots of a finite set of generators. Bézout identities show the inverse of every denominator factor lies in the algebra obtained by adjoining this integral parameter. This proves finiteness and gives the normalization.

For any finite marking, `canonical` gives a unique mixed Tate structure on the original relative degree-one cohomology compatible with all enlarged logarithmic presentations. `marked` covers every nonzero marking ideal, including the unit ideal defining the empty marking. The [rational curve theorem](#perioddelignerationalcurves) proves strict functoriality and polarizability of the grades.

</details>

<a name="perioddelignenormalizedline"></a>

<details>
<summary>Mixed Hodge structures for affine curves with rational normalization · <code>PeriodDeligneNormalizedLine</code></summary>

[Lean source](../PeriodDeligneNormalizedLine.lean) · [Supporting files](../PeriodDeligneNormalizedLine/)

`SharpPeriods.DeligneNormalizedLine.verified` applies to a complex algebra R and an ideal I. The model gives a finite injective birational map from R to the ring of a punctured affine line. The marking V(I) must contain the conductor locus and have a finite nonempty inverse image. The model lists this inverse image without repetitions. The comparison concerns the ordinary relative cohomology of the complex points of Spec R and Spec(R/I).

The map to the original pair from the marked normalization induces an isomorphism on integral homology in every degree. In degree one, `mixed` and `graded` construct a mixed Tate structure. `polarized` gives polarizability of its grades. Its Hodge and weight steps are inverse images of the logarithmic and endpoint steps under the actual cohomology pullback. The splitting criterion tests the original integral lattice.

All algebraic maps of these pairs are strict morphisms. For dominant maps the proof uses the universal property of normalization. For non-dominant maps it proves a lifting theorem by lying over and constancy of an algebraically dependent parameter. Thus `independent` applies even to unrelated choices of normalization map, coordinates, punctures and marks. The group does not assume any Hodge data or comparison map as input.

</details>

<a name="perioddelignerationalcurves"></a>

<details>
<summary>Absolute and relative H¹ of rational affine curves · <code>PeriodDeligneRationalCurves</code></summary>

[Lean source](../PeriodDeligneRationalCurves.lean) · [Supporting files](../PeriodDeligneRationalCurves/)

`SharpPeriods.DeligneRationalCurves.verified` gives filtrations on the ordinary integral Betti cohomology of an affine curve with a rational normalization. The marking is any finite set of complex points, including the empty set. It can omit every singular point. `Chart` specifies a finite injective birational map from the coordinate ring to the ring of a punctured affine line.

The proof constructs a finite auxiliary marking containing the conductor locus. Its relative cohomology maps onto that of the original pair, with kernel contained in weight zero. The quotient is mixed Tate and has polarizable grades. `formula` computes both filtrations as the images of the steps from any such enlargement. `independent` proves that the entire structure is independent of the normalization chart, the auxiliary marking and its enumeration. `natural` treats arbitrary regular maps carrying the specified marks to marks. No dominance assumption is needed.

`singular` gives an absolute example with a nonsplit rational weight extension. It is the singular affine scheme obtained by identifying 1 and 2 in the multiplicative group.

</details>

<a name="perioddelignecurvedegrees"></a>

<details>
<summary>Algebraic pairs on integral affine rational curves · <code>PeriodDeligneCurveDegrees</code></summary>

[Lean source](../PeriodDeligneCurveDegrees.lean)

`SharpPeriods.DeligneCurveDegrees.verified` covers every finite-type integral affine complex algebra whose fraction field is the rational function field in one variable. The closed relative part can be any ideal locus, including the empty locus and the whole curve. The ambient curve may be singular.

In degree one, `first` identifies the steps with the images of the logarithmic filtrations of any normalized enlarged pair when the marking is proper. The construction in `DeligneRationalCurves` takes care of the singular fibers of normalization. In degree zero the structure has type (0,0), and all higher cohomology vanishes. `comparison` gives independence from every normalization chart, Tate weights and integral polarizability on the even grades. `natural` gives functoriality for all regular maps respecting the two closed markings on complex points. Strictness follows by `DeligneGeometry.Mixed.Maps.strict`.

The cohomology and integral lattice are those of the relative singular complex of points. This construction concerns individual affine pairs and their maps. It gives no assertion on variations of a family or on higher-genus normalizations.

</details>

## Descending through a finite modification

Add the exceptional points to the marking and pull the enlarged marking back to the source. [Excision](#perioddeligneexcision) identifies the relative groups when points outside the marking lift uniquely and the neighborhood hypotheses hold. The [descent theorem](#perioddelignefinitemodification) lists the mixed structures and compatibility needed on the source to forget the extra marks.

<a name="perioddelignemarked"></a>

<details>
<summary>Arbitrary finite sets of marked complex points · <code>PeriodDeligneMarked</code></summary>

[Lean source](../PeriodDeligneMarked.lean)

`SharpPeriods.DeligneMarked.verified : Claims` constructs the finite reduced marking as an actual closed immersion into any complex scheme locally of finite type. It uses the finite coproduct of complex points, with its realization as the spectrum of a product. No affine neighborhood for the whole point set is required.

When the ambient scheme satisfies the intrinsic absolute purity criterion, the original finite marked subset then has a unique mixed Hodge structure in each degree computed by every such reduced presentation. The theorem proves the weight formula and functoriality along all regular maps that carry marked points to marked points. It applies to the empty marking, arbitrary finite subsets of projective spaces and of both all-genus families in `DeligneExamples`.

</details>

<a name="perioddeligneclosedsupports"></a>

<details>
<summary>Closed algebraic markings · <code>PeriodDeligneClosedSupports</code></summary>

[Lean source](../PeriodDeligneClosedSupports.lean)

`SharpPeriods.DeligneClosedSupports.verified` proves `Claims`. The inverse image of a scheme-theoretic closed set consists precisely of the complex points of its vanishing-ideal subscheme. Closed algebraic markings are stable under inverse images and finite union. On separated finite-type schemes they have deformable neighborhoods and all relative cohomology groups carry full integral lattices.

</details>

<a name="perioddelignefinitemarks"></a>

<details>
<summary>Removal of a discrete marking · <code>PeriodDeligneFiniteMarks</code></summary>

[Lean source](../PeriodDeligneFiniteMarks.lean)

`SharpPeriods.DeligneFiniteMarks.verified` treats any topological space with two nested discrete markings. Enlarging the marking induces an injection on integral degree-one homology and an isomorphism in higher degrees. The corresponding pullback on complex degree-one cohomology is surjective. It is an integral isomorphism in degree one if the larger marking has at most one point.

The proof contracts positive-degree singular chains with discrete image by the constant-simplex homotopy. The degree-zero augmentation gives the singleton case, without assumptions on connectedness.

</details>

<a name="perioddelignefiniteextras"></a>

<details>
<summary>Adding finitely many points to a closed marking · <code>PeriodDeligneFiniteExtras</code></summary>

[Lean source](../PeriodDeligneFiniteExtras.lean)

`SharpPeriods.DeligneFiniteExtras.verified` proves `Claims`. For a T₁ space and a closed subset, adding finitely many new marked points gives surjective pullback on complex relative cohomology in positive degree. It gives isomorphisms on integral relative homology from degree two onwards. The proof separates the old marked chains from constant simplices at new points.

</details>

<a name="perioddeligneexcision"></a>

<details>
<summary>Integral relative homology under a modification · <code>PeriodDeligneExcision</code></summary>

[Lean source](../PeriodDeligneExcision.lean) · [Supporting files](../PeriodDeligneExcision/)

The closed result `SharpPeriods.DeligneExcision.verified` applies to a closed continuous map f from X to Y and a closed subset B of Y. The marking A of X must be the full inverse image of B. Every point outside B must have exactly one lift. Both markings need neighborhoods which deform into them while preserving them.

Under these hypotheses the actual map of pairs induces isomorphisms on integral singular homology in every degree. On cohomology the resulting linear equivalence is the ordinary pullback and identifies the integral lattices exactly. There is no hypothesis on the fibers above B.

`Chains` relates integral relative singular chains to ambient chains modulo those supported on the marking, then proves excision by subdivision of chains and their boundaries. The root contracts the errors from enlarging the marking. Closedness produces compatible neighborhoods on both sides. The argument needs no uniform bound on the neighborhood size.

</details>

<a name="perioddelignemodification"></a>

<details>
<summary>Algebraic modifications and relative cohomology · <code>PeriodDeligneModification</code></summary>

[Lean source](../PeriodDeligneModification.lean)

`SharpPeriods.DeligneModification.verified` applies to any universally closed morphism between separated finite-type complex schemes. The target marking is a closed subscheme. Each complex point outside it must have a unique preimage. An algebraic isomorphism after pullback over a covering of this complement suffices. The source marking is the scheme-theoretic inverse image.

The comparison is an isomorphism on the actual relative integral singular homology of the two total spaces and on every scheme-theoretic fiber over any locally finite-type complex base. The result allows arbitrary singularities and exceptional fibers. Neighborhood deformations follow from semialgebraic triangulation on complex points.

Given a mixed Hodge structure on the relative cohomology of a modified fiber, `canonical` produces the unique structure on the original relative cohomology for which the actual pullback is a morphism. The comparison is unconditional under the stated geometric hypotheses. Construction of the structure on the modified fiber, and its geometric functoriality under further maps, are separate questions.

</details>

<a name="perioddeligneexceptional"></a>

<details>
<summary>Relative cohomology under a finite modification · <code>PeriodDeligneExceptional</code></summary>

[Lean source](../PeriodDeligneExceptional.lean)

`SharpPeriods.DeligneExceptional.verified` constructs an effective mixed Hodge structure on each cohomology group of a separated finite-type complex scheme with an arbitrary finite marking. The input `Model` requires a finite scheme map from a smooth scheme satisfying `DeligneTerms.Pure`, bijective on complex points outside a finite exceptional set.

Enlarging the marking to include the exceptional points makes projection an isomorphism on integral relative homology. Pullback transfers the smooth marked filtration to the enlarged pair. In positive degree, forgetting the extra marks is surjective on cohomology, with kernel in weight zero. The degree-zero structure is of type (0,0). The resulting groups and lattices belong to the original pair. Existence of a suitable modification in general is a separate geometric question.

</details>

<a name="perioddeligneexceptionalmaps"></a>

<details>
<summary>Independence and weights for a finite modification · <code>PeriodDeligneExceptionalMaps</code></summary>

[Lean source](../PeriodDeligneExceptionalMaps.lean)

`SharpPeriods.DeligneExceptionalMaps.verified` proves strict functoriality of the filtrations on ordinary relative Betti cohomology for every commutative square of the finite modifications of [`PeriodDeligneExceptional`](#perioddeligneexceptional) whose base map respects the original markings. The larger markings may vary arbitrarily. The resulting filtrations are independent of every such enlargement and of every comparable modification. On an ambient scheme satisfying `DeligneTerms.Pure`, they equal the intrinsic structure for the finite marking.

In positive degree k, restriction to the unmarked source of the modification is surjective. Weight k−1 is exactly its kernel. There are no other steps between zero and the whole space. The comparison assumes a pure smooth source, a finite map bijective off a finite subset, and a finite marking on the original separated finite-type scheme. A map between two such models is required for the comparison between them.

</details>

<a name="perioddeligneexceptionalpolarization"></a>

<details>
<summary>Polarizations for finite modifications and markings · <code>PeriodDeligneExceptionalPolarization</code></summary>

[Lean source](../PeriodDeligneExceptionalPolarization.lean)

`SharpPeriods.DeligneExceptionalPolarization.verified` proves integral polarizability of every weight quotient, in every cohomological degree, for the structure of [`PeriodDeligneExceptionalMaps`](#perioddeligneexceptionalmaps). It requires a finite scheme map bijective on complex points away from a finite exceptional set, a pure source with integrally polarizable absolute cohomology, and a finite marking on the original scheme.

In degrees at least two, the map to absolute cohomology on the pure source is bijective. In degree one, the weight-one part inherits the polarization from the pure source. Weight zero has type (0,0). The identity modification gives unconditional results for projective spaces and both families of projective hyperelliptic curves of [`PeriodPureHyperHodge`](curves.md#periodpurehyperhodge) with arbitrary finite point markings. This is a result about the fibers. A parallel polarization in a varying family requires additional compatibility.

</details>

<a name="perioddelignefinitemodification"></a>

<details>
<summary>Mixed structures and polarizations through finite modifications · <code>PeriodDeligneFiniteModification</code></summary>

[Lean source](../PeriodDeligneFiniteModification.lean)

`SharpPeriods.DeligneFiniteModification.verified` proves `Claims`. The source of a finite modification carries mixed structures for finite markings, with weight-zero kernel in degree one, trivial degree zero, integral graded polarizability, and compatibility with enlargement. There are unique complex lifts off a finite exceptional set. All these are inputs. Excision with the enlarged marking gives an integral isomorphism with the source. Forgetting the auxiliary marks gives an effective graded-polarizable structure on the original cohomology. Integral graded polarizability also descends under any surjection of mixed structures or restriction along any injection.

</details>

<a name="perioddelignemodificationtheory"></a>

<details>
<summary>Functoriality of mixed descent · <code>PeriodDeligneModificationTheory</code></summary>

[Lean source](../PeriodDeligneModificationTheory.lean)

`SharpPeriods.DeligneModificationTheory.verified` proves `Claims`. The weight-zero part of relative degree one is the kernel of pullback to the absolute cohomology of the modifying scheme. Pullback is surjective in degree one and bijective in higher degrees. An arbitrary map of original pairs induces a morphism of the mixed structures when the mapping model is smooth and integral and model-to-model morphisms preserve the given structures. A regular lift is constructed when the image leaves the exceptional set. In the remaining case the positive-degree pullback is zero.

</details>

<a name="perioddelignefinitesection"></a>

<details>
<summary>Lifting through a finite map · <code>PeriodDeligneFiniteSection</code></summary>

[Lean source](../PeriodDeligneFiniteSection.lean)

`DeligneFiniteSection.verified` constructs a unique scheme section of a finite morphism with smooth integral target over the complex numbers when every complex point of a dense Zariski open has exactly one lift. It applies even to a reducible or nonreduced source. The affine proof uses normality and characteristic-zero birationality. Agreement on dense sets of complex points and separatedness glue the local lifts.

</details>

<a name="perioddeligneuniquemodification"></a>

<details>
<summary>Mixed structures independent of a finite modification · <code>PeriodDeligneUniqueModification</code></summary>

[Lean source](../PeriodDeligneUniqueModification.lean)

`SharpPeriods.DeligneUniqueModification.verified` proves `Claims` on relative Betti cohomology over the complex numbers. Each modification is finite, has a pure smooth source, and induces unique lifts of complex points outside a finite exceptional set. The original schemes are separated and of finite type, with finite marked sets. The source model of a map of pairs is integral. The target model can have several components.

If the image meets the target beyond the exceptional set, the base change of the finite map over the smooth integral model has a unique algebraic section. Otherwise the original map has finite image on complex points. Its relative pullback in positive degree vanishes by enlarging the target marking and using surjectivity of the forgetful map. Degree zero has trivial Hodge type. Both cases give preservation of the two filtrations. Applying this to the identity gives independence of models when one smooth source is integral. Existence of the modifications is an input.

</details>

## Normalizing and completing an integral curve

The [normalization](#perioddelignecurvenormalization) gives a smooth curve and the conductor controls the exceptional locus. To see where logarithmic poles are allowed, follow the two affine patches of the [projective completion](#perioddelignecurvecompletion). The [comparison of compactifications](#perioddelignecompactification) identifies the missing points under a change of model.

<a name="perioddelignedimensionone"></a>

<details>
<summary>Dimension of an integral complex scheme · <code>PeriodDeligneDimensionOne</code></summary>

[Lean source](../PeriodDeligneDimensionOne.lean)

`SharpPeriods.DeligneDimensionOne.verified` proves `Claims`. The structure morphism determines a complex algebra structure on the scheme function field. Its transcendence degree is that of any nonempty affine coordinate chart. Thus the degree-one condition is intrinsic, agrees with the usual affine criterion, and holds for every smooth integral curve.

</details>

<a name="perioddelignenormalalgebra"></a>

<details>
<summary>Smooth integral complex algebras are normal · <code>PeriodDeligneNormalAlgebra</code></summary>

[Lean source](../PeriodDeligneNormalAlgebra.lean)

`DeligneNormalAlgebra.verified` proves finiteness and birationality of normalization for every finite-type complex domain. If the algebra is smooth, it is integrally closed.

The proof uses Noether normalization and the finiteness theorem for separable field extensions over an integrally closed Noetherian ring. Derivations preserve the integral closure and hence preserve the conductor. This nonzero ideal is the unit ideal on smooth differential coordinate charts. Clearing denominators descends normality to the original ring.

</details>

<a name="perioddeligneintegralderivative"></a>

<details>
<summary>Integral closure and derivations · <code>PeriodDeligneIntegralDerivative</code></summary>

[Lean source](../PeriodDeligneIntegralDerivative.lean)

`DeligneIntegralDerivative.verified` proves that a derivation of the fraction field preserving a Noetherian domain containing the rationals preserves its integral closure. The proof takes repeated commutators of iterated derivations with multiplication by one integral element. If one denominator clears all powers of that element, its square clears all powers of the derivative. Noetherianity turns this uniform bound into integrality.

</details>

<a name="perioddelignenormalcurve"></a>

<details>
<summary>Smoothness of an affine normal curve · <code>PeriodDeligneNormalCurve</code></summary>

[Lean source](../PeriodDeligneNormalCurve.lean)

`SharpPeriods.DeligneNormalCurve.verified` proves `Claims`. An integrally closed complex affine domain of transcendence degree one is smooth of relative dimension one over the complex numbers. Each maximal ideal is nonzero. A uniformizer of its discrete valuation ring can be chosen in the original ring by clearing a unit denominator. The resulting projection to the line is flat by torsion freeness. It is unramified at the given maximal ideal by the maximal ideal and residue field criteria. Étale neighborhoods therefore cover the scheme. No parametrization or smoothness certificate is an input.

</details>

<a name="perioddelignelocalcurve"></a>

<details>
<summary>Local rings of smooth integral curves · <code>PeriodDeligneLocalCurve</code></summary>

[Lean source](../PeriodDeligneLocalCurve.lean)

`SharpPeriods.DeligneLocalCurve.verified` proves `Claims`. Noether normalization and the rank of Kähler differentials give Krull dimension at most one on every nonempty affine chart of an integral smooth complex curve. Integral closedness and finite generation give a Dedekind domain. All scheme stalks are valuation rings, including the generic stalk. Smoothness of relative dimension one and integrality are inputs. The curve need not be proper.

</details>

<a name="perioddelignegenericnormalization"></a>

<details>
<summary>Finite normalization of complex schemes · <code>PeriodDeligneGenericNormalization</code></summary>

[Lean source](../PeriodDeligneGenericNormalization.lean)

`SharpPeriods.DeligneGenericNormalization.verified` proves `Claims`. The model is Mathlib's relative normalization in the map from the spectrum of the function field. On every nonempty affine open, the global sections of the preimage are isomorphic over the original sections to their intrinsic integral closure in the fraction field. Every integral complex scheme locally of finite type has a finite normalization. No dimension or properness condition is needed.

</details>

<a name="perioddelignenormalization"></a>

<details>
<summary>Normalization and relative Betti comparison · <code>PeriodDeligneNormalization</code></summary>

[Lean source](../PeriodDeligneNormalization.lean) · [Supporting files](../PeriodDeligneNormalization/)

`SharpPeriods.DeligneNormalization.verified` uses a finite injective algebra map f from R to S and a fraction expression over R for every element of S. When S is a normal domain, `closure` proves that S is the integral closure of R in their common fraction field. The universal lifting property applies to injective maps from R to any normal domain.

`nonzero` gives one denominator clearing all of S. The conductor consists of the elements of R whose multiples of S lie in R. If S is of finite type over ℂ and the marking contains the zero locus of the conductor, `integral_iso` identifies the actual integral relative homology of Spec R and Spec S, with the scheme-theoretic inverse marking on Spec S. Inclusion of the marking ideal in the radical of the conductor suffices. Artin–Tate supplies finite type on R. `point` proves unique lifting outside the conductor by an explicit evaluation formula.

</details>

<a name="perioddelignebirational"></a>

<details>
<summary>Finite maps of generic degree one · <code>PeriodDeligneBirational</code></summary>

[Lean source](../PeriodDeligneBirational.lean)

`DeligneBirational.verified` proves that an injective finite homomorphism between integral affine complex algebras is birational if its map on complex points is injective above a nonempty principal open. Over an integrally closed domain the finite map has a scheme section even if the source is reducible or has nilpotents.

To test uniqueness in arbitrary fields, the proof specializes two images in one finitely generated subalgebra, keeping a potential difference and the chosen denominator nonzero. Separability then forces the extension of fraction fields to have degree one. Lying over the generic point suffices in the reducible case.

</details>

<a name="perioddelignecurvenormalization"></a>

<details>
<summary>Smoothness of the intrinsic normalization of a curve · <code>PeriodDeligneCurveNormalization</code></summary>

[Lean source](../PeriodDeligneCurveNormalization.lean)

`SharpPeriods.DeligneCurveNormalization.verified` proves `Claims`. On the preimage of each nonempty affine open, the actual normalization map of the integral complex scheme is finite and birational as a map of complex algebras. If the scheme is locally of finite type and its intrinsic function field has transcendence degree one, these defining affine rings are smooth of relative dimension one. Hence the entire normalization is smooth. The original curve may be singular.

</details>

<a name="perioddelignecurveconductor"></a>

<details>
<summary>Exceptional points of the normalization · <code>PeriodDeligneCurveConductor</code></summary>

[Lean source](../PeriodDeligneCurveConductor.lean)

`SharpPeriods.DeligneCurveConductor.verified` proves `Claims`. The normalization of a separated integral complex curve locally of finite type has unique complex lifts outside a finite exceptional set. The conductor supplies a nonempty open with this property. Surjectivity on scheme points and finiteness of proper closed subsets on the smooth normalization imply finiteness of the complement. Every closed immersion into the original curve gives a finite marking or the entire set of complex points.

</details>

<a name="perioddelignecurvefield"></a>

<details>
<summary>Finite parameters on an affine curve · <code>PeriodDeligneCurveField</code></summary>

[Lean source](../PeriodDeligneCurveField.lean)

`SharpPeriods.DeligneCurveField.verified` proves `Claims`. Any normal finite-type complex domain of transcendence degree one is isomorphic to the integral closure of a polynomial line in its function field. There is a transcendental parameter over whose rational function field the extension is finite. The reciprocal parameter has the same property. Both integral closures are finite-type Dedekind domains of transcendence degree one.

</details>

<a name="perioddelignecurveequation"></a>

<details>
<summary>Controlling rational functions at infinity · <code>PeriodDeligneCurveEquation</code></summary>

[Lean source](../PeriodDeligneCurveEquation.lean)

`SharpPeriods.DeligneCurveEquation.verified` proves `Claims`. A finite set of integral functions over the polynomial parameter satisfies monic equations with a common degree bound for all coefficients. For every sufficiently large N, dividing each function by the Nth power of the parameter gives an integral function on the reciprocal chart. The exponent is existential.

</details>

<a name="perioddelignecurvecoordinates"></a>

<details>
<summary>Two affine algebras in projective coordinates · <code>PeriodDeligneCurveCoordinates</code></summary>

[Lean source](../PeriodDeligneCurveCoordinates.lean)

`SharpPeriods.DeligneCurveCoordinates.verified` proves `Claims`. The theorem constructs a finite coordinate list in the curve function field. The list contains every power from 0 to N. It generates the normalized affine ring on one patch, and after division by the Nth power of the parameter it generates the normalized ring on the other patch. Each coordinate satisfies a monic equation with bounded coefficients on at least one side.

</details>

<a name="perioddelignecurvecone"></a>

<details>
<summary>Covering a projective curve by its two normalized patches · <code>PeriodDeligneCurveCone</code></summary>

[Lean source](../PeriodDeligneCurveCone.lean)

`SharpPeriods.DeligneCurveCone.verified` proves `Claims`. The homogeneous cone of the finite coordinate list defines a complex projective scheme. Its two extreme powers give basic opens that cover every scheme point. If both powers belonged to a homogeneous prime, all intermediate powers would belong to it. Homogenizing the monic equations using their bounded coefficients then forces every generator into that prime. This contradicts its relevance in Proj.

</details>

<a name="perioddelignecurvecompletion"></a>

<details>
<summary>Projective completion of a normal affine curve · <code>PeriodDeligneCurveCompletion</code></summary>

[Lean source](../PeriodDeligneCurveCompletion.lean)

`SharpPeriods.DeligneCurveCompletion.verified` proves `Claims`. Every normal finite-type complex domain of transcendence degree one has an open immersion of its spectrum into a smooth integral projective curve. The complement on complex points is finite. The proof embeds the homogeneous coordinate model as a closed subscheme of a projective space. Coordinate ratios identify its two covering affine patches with the normalizations over a parameter and its reciprocal, giving smoothness and the original affine embedding.

</details>

<a name="perioddeligneproperextension"></a>

<details>
<summary>Extending regular maps to a proper scheme · <code>PeriodDeligneProperExtension</code></summary>

[Lean source](../PeriodDeligneProperExtension.lean)

`SharpPeriods.DeligneProperExtension.verified` proves `Claims`. Every morphism from a nonempty open subscheme of a smooth integral complex curve to any proper complex scheme extends uniquely to the whole curve. At each stalk the valuative criterion yields a lifting that agrees at the generic point. Spreading this morphism gives a representative of the same rational map. Its regular domain is therefore the whole source. There is no hypothesis at the missing points.

</details>

<a name="perioddelignelocalimmersion"></a>

<details>
<summary>From local open embeddings to an open immersion · <code>PeriodDeligneLocalImmersion</code></summary>

[Lean source](../PeriodDeligneLocalImmersion.lean)

`SharpPeriods.DeligneLocalImmersion.verified` proves `Claims`. For a morphism out of a separated integral complex scheme, an open immersion on a cover by open subschemes gives an open immersion globally. Separatedness makes the local inverse agree with the identity on the entire preimage of a chart by agreement on a dense open. This gives pointwise injectivity. The remaining conditions are openness and stalk isomorphisms.

</details>

<a name="perioddelignesmoothcompletion"></a>

<details>
<summary>Projective completion of any separated smooth integral curve · <code>PeriodDeligneSmoothCompletion</code></summary>

[Lean source](../PeriodDeligneSmoothCompletion.lean)

`SharpPeriods.DeligneSmoothCompletion.verified` proves `Claims`. A separated complex scheme smooth of relative dimension one and integral embeds openly into an integral smooth projective curve, with finite complement on complex points. A proper such scheme is projective. The proof completes one affine chart and extends its map across all missing points. On every other chart the extended map agrees with the isomorphism between the two projective completions determined by their common dense open. No compactification or projective embedding of the input is assumed.

</details>

<a name="perioddelignecompactification"></a>

<details>
<summary>Comparing complete smooth curves · <code>PeriodDeligneCompactification</code></summary>

[Lean source](../PeriodDeligneCompactification.lean)

`SharpPeriods.DeligneCompactification.verified` proves `Claims`. An isomorphism between nonempty open subschemes of smooth proper integral complex curves extends uniquely to an isomorphism of the proper curves. For complements of finite sets, the extension recovers the exact missing points. The proof extends both maps by the valuative criterion and uses separatedness and density for the inverse identities. The proper models are inputs.

</details>

<a name="perioddelignepunctures"></a>

<details>
<summary>Closed markings and finite complements of curves · <code>PeriodDelignePunctures</code></summary>

[Lean source](../PeriodDelignePunctures.lean)

`SharpPeriods.DelignePunctures.verified` proves `Claims`. Smooth integral complex curves always have infinitely many complex points. On a quasi-compact curve every proper closed subset of the scheme is finite. A closed immersion gives either a finite marking or the entire set of complex points. A finite complement is always nonempty. These statements allow nonreduced markings.

</details>

## Assembling singular and reducible curve pairs

The [curve theorem](#perioddelignecurves) allows nonreduced schemes and markings containing whole components. Its proof starts on integral pieces, [adds finitely many marks](#perioddelignecomponentcover) to separate the components and [forgets the extra marks](#perioddelignecurvegluing) after computing the cohomology on those pieces.

<a name="perioddelignecurves"></a>

<details>
<summary>The intrinsic mixed Hodge structures of algebraic curves · <code>PeriodDeligneCurves</code></summary>

[Lean source](../PeriodDeligneCurves.lean)

`SharpPeriods.DeligneCurves.verified` proves `Claims`. This theorem applies to every separated scheme of finite type over the complex numbers and of Krull dimension at most one, with any closed subscheme as marking. The ambient scheme may be reducible, singular, noncompact or nonreduced. A marking may include entire components. In each degree the output is an effective, graded-polarizable mixed Hodge structure on relative cohomology with its integral lattice modulo torsion. It is functorial for regular maps respecting the marked complex points and unique subject to [`Intrinsic`](../PeriodDeligneCurves.lean#L42).

The characterization requires weight zero in degree zero and compatible pullbacks through every enlargement of the marking separating the components. It determines the filtrations through the reduced integral pieces, whose structures in turn are intrinsic to the algebraic logarithmic forms on the smooth projective completions of their normalizations and to the finite modification maps. The theorem concerns the individual pairs and their maps. It does not assert the admissibility of a varying family of arbitrary singular curves.

</details>

<a name="perioddelignedimensionbound"></a>

<details>
<summary>Dimension and the component criterion · <code>PeriodDeligneDimensionBound</code></summary>

[Lean source](../PeriodDeligneDimensionBound.lean)

`SharpPeriods.DeligneDimensionBound.verified` proves `Claims`. The component criterion for the curve construction implies Krull dimension at most one. The converse follows from the curve classification. Scheme isomorphisms preserve the bound.

</details>

<a name="perioddelignecurvedimension"></a>

<details>
<summary>Krull dimension at most one · <code>PeriodDeligneCurveDimension</code></summary>

[Lean source](../PeriodDeligneCurveDimension.lean)

`SharpPeriods.DeligneCurveDimension.verified` proves `Claims`. A bound of one on the Krull dimension of the underlying scheme forces each reduced irreducible component to have transcendence degree one or zero. Degree zero gives a single underlying point. On a separated finite-type scheme of this dimension the complex points where distinct components meet form a finite set.

</details>

<a name="perioddeligneirreduciblecomponents"></a>

<details>
<summary>The reduced components and their universal property · <code>PeriodDeligneIrreducibleComponents</code></summary>

[Lean source](../PeriodDeligneIrreducibleComponents.lean)

`SharpPeriods.DeligneIrreducibleComponents.verified` proves `Claims`. Each irreducible component has a canonical integral closed subscheme structure. These components cover the complex points. They are finite in number for finite-type schemes. Every regular map from an integral complex scheme factors through one of them. No reducedness of the target is required.

</details>

<a name="perioddelignesmoothcurves"></a>

<details>
<summary>Canonical relative Hodge structures on every smooth integral curve · <code>PeriodDeligneSmoothCurves</code></summary>

[Lean source](../PeriodDeligneSmoothCurves.lean)

`SharpPeriods.DeligneSmoothCurves.verified` proves `Claims`. Every separated smooth integral complex curve with an arbitrary closed algebraic marking has an effective graded-polarizable mixed structure on its relative Betti cohomology in every degree. The structure is uniquely specified by integration on the smooth projective compactification, and is functorial for regular maps preserving the marking. Both compactification and compatibility of the maps with the compactifications are derived. This is a result on individual complex schemes. It uses the projective and punctured curve theorems in [`PeriodPureAll`](curves.md#periodpureall).

</details>

<a name="perioddelignepropercurves"></a>

<details>
<summary>Proper finite presentations of curves · <code>PeriodDeligneProperCurves</code></summary>

[Lean source](../PeriodDeligneProperCurves.lean)

`SharpPeriods.DeligneProperCurves.verified` proves `Claims`. On a proper smooth integral complex curve, the form filtration from the ordinary marked de Rham complex agrees with the intrinsic mixed structure. The proof derives projectivity from properness and applies the comparison with logarithmic differentials. For any simultaneous enlargement at a finite modification by such a curve, the resulting flags agree with those from every finite curve model, including the normalization of an integral curve.

</details>

<a name="perioddelignecurvemodels"></a>

<details>
<summary>Independence of smooth models of a singular curve · <code>PeriodDeligneCurveModels</code></summary>

[Lean source](../PeriodDeligneCurveModels.lean)

`SharpPeriods.DeligneCurveModels.verified` proves `Claims`. Any separated integral complex curve locally of finite type has a finite modification by an open subset of an integral smooth projective curve. The induced mixed structures on the relative Betti cohomology of the original scheme agree in all degrees for all such modifications and all admissible finite enlargements of the marks. If the original scheme is already smooth, they agree with direct integration in any compactification. Regular morphisms preserve the two filtrations. No comparison maps between compactifications or modifications are inputs.

</details>

<a name="perioddeligneintegralcurves"></a>

<details>
<summary>Intrinsic relative mixed Hodge structures of integral complex curves · <code>PeriodDeligneIntegralCurves</code></summary>

[Lean source](../PeriodDeligneIntegralCurves.lean)

`SharpPeriods.DeligneIntegralCurves.verified` proves `Claims`. The input is a separated integral complex scheme locally of finite type whose function field has transcendence degree one, and an arbitrary closed algebraic marking. In every degree the actual relative Betti cohomology has a unique effective graded-polarizable mixed structure agreeing with smooth compactification and finite modification. All maps of pairs preserve these filtrations. The construction uses the scheme normalization, logarithmic integrals on its smooth projective completion, integral excision, and descent by forgetting extra marked points. A whole-curve marking gives zero cohomology. The theorem concerns individual curves, including nonproper and singular ones. Variation in families and comparison with a filtered direct image have additional requirements.

</details>

<a name="perioddelignecurvecomponents"></a>

<details>
<summary>Mixed structures on integral pieces · <code>PeriodDeligneCurveComponents</code></summary>

[Lean source](../PeriodDeligneCurveComponents.lean)

`SharpPeriods.DeligneCurveComponents.verified` proves `Claims`. All closed algebraic markings of separated integral curves and points are allowed. The structures are effective and graded-polarizable, and every regular map of marked integral pieces respects them. The kernel from forgetting any part of a degree-one marking lies in weight zero.

</details>

<a name="perioddelignecomponentcover"></a>

<details>
<summary>Separating the irreducible components · <code>PeriodDeligneComponentCover</code></summary>

[Lean source](../PeriodDeligneComponentCover.lean)

`SharpPeriods.DeligneComponentCover.verified` proves `Claims`. On a separated curve of finite type over the complex numbers, any marking can be enlarged by a finite set to contain the component intersections and to meet every component. For closed algebraic markings, the relative Betti group of the enlarged pair is the product of the relative groups of the reduced components. The isomorphism uses pullback and detects integral classes.

</details>

<a name="perioddeligneclosedcover"></a>

<details>
<summary>Cohomology of a closed cover with marked intersections · <code>PeriodDeligneClosedCover</code></summary>

[Lean source](../PeriodDeligneClosedCover.lean)

`SharpPeriods.DeligneClosedCover.verified` proves `Claims`. A finite closed cover has a unique lift away from the marking. When every piece meets the marking and the marking and its inverse images have deformable neighborhoods, pullback realizes the relative cohomology as a product and identifies the integral lattice exactly. The proof applies excision to the disjoint union and then uses the component retractions.

</details>

<a name="perioddeligneunpointedcover"></a>

<details>
<summary>Relative cohomology of finite closed presentations · <code>PeriodDeligneUnpointedCover</code></summary>

[Lean source](../PeriodDeligneUnpointedCover.lean)

`SharpPeriods.DeligneUnpointedCover.verified` proves `Claims`. The joint pullback identifies the positive-degree relative cohomology of the target with the product on the sources. The finite family has nonempty sources, a closed map on complex points and unique lifting outside the algebraic marking. Individual inverse images of the marking may be empty. Adding one point to such a source and using the relative exact sequence removes the need to choose base points in the original marking.

</details>

<a name="perioddelignecurvegluing"></a>

<details>
<summary>Removing the extra points · <code>PeriodDeligneCurveGluing</code></summary>

[Lean source](../PeriodDeligneCurveGluing.lean)

`SharpPeriods.DeligneCurveGluing.verified` proves `Claims`. The relative mixed Hodge structure of the enlarged scheme pair is characterized on every reduced component. Forgetting the extra markings is surjective in positive degree and its kernel lies in weight zero. This yields effective graded-polarizable structures on the actual relative cohomology of the original pair in all degrees.

</details>

<a name="perioddelignecomponentmaps"></a>

<details>
<summary>Independence of the enlargement · <code>PeriodDeligneComponentMaps</code></summary>

[Lean source](../PeriodDeligneComponentMaps.lean)

`SharpPeriods.DeligneComponentMaps.verified` proves `Claims`. Every regular map between pairs of separated finite-type curves preserves the structures from every pair of enlargements. It need only preserve the original markings. The proof factors maps from reduced integral components through components of the target and descends their comparisons through the maps forgetting extra points. Integral curves retain their original intrinsic structures.

</details>

<a name="perioddelignesmoothcomparison"></a>

<details>
<summary>A universal comparison for algebraic curve pairs · <code>PeriodDeligneSmoothComparison</code></summary>

[Lean source](../PeriodDeligneSmoothComparison.lean)

`SharpPeriods.DeligneSmoothComparison.verified` proves `Claims`. In every degree the constructed Hodge structure agrees with any other mixed structure satisfying the usual degree-zero condition and functorial compatibility with smooth logarithmic curve pairs after adjoining finitely many marked points. In positive degree it suffices to check one of the finite presentations by smooth curves. This gives a uniqueness result for alternative cohomological realizations. It does not construct a general theory of mixed Hodge modules.

</details>

## Reading the filtrations on a curve

In relative degree one, use [logarithmic integrals on the smooth sheets](#perioddelignecurveperiods) to test membership in the first Hodge step. [Restriction to the sheets](#perioddelignecurveweights) detects the lower weights. [Periods around the punctures](#perioddelignecurveresidues) give the weight-two quotient, with one zero-sum condition on each active sheet.

<a name="perioddelignecurvesheets"></a>

<details>
<summary>Smooth logarithmic presentations · <code>PeriodDeligneCurveSheets</code></summary>

[Lean source](../PeriodDeligneCurveSheets.lean)

`SharpPeriods.DeligneCurveSheets.verified` proves `Claims`. Every separated complex scheme of finite type and Krull dimension at most one with a closed algebraic marking admits a finite presentation by smooth integral curves with smooth projective completions. It covers every point outside an enlarged mark uniquely. Only finitely many points are added. The construction omits entire marked components and isolated points, and normalizes the remaining curves. Pullback of the enlarged marking to each source is finite and meets the source.

</details>

<a name="perioddelignecurveflags"></a>

<details>
<summary>Degree bounds and the pure even-degree steps · <code>PeriodDeligneCurveFlags</code></summary>

[Lean source](../PeriodDeligneCurveFlags.lean)

`SharpPeriods.DeligneCurveFlags.verified` proves `Claims`. Cohomology of a curve pair vanishes above degree two. Its nonzero groups outside degree one have diagonal Hodge type and weight equal to the degree. Degree one has weights from zero through two and its only possible intermediate Hodge step is the first. These statements hold on the original pair, with arbitrary singularities, punctures and algebraic markings.

</details>

<a name="perioddelignecurveperiods"></a>

<details>
<summary>Logarithmic periods on arbitrary singular curve pairs · <code>PeriodDeligneCurvePeriods</code></summary>

[Lean source](../PeriodDeligneCurvePeriods.lean)

`SharpPeriods.DeligneCurvePeriods.verified` proves `Claims`. The main theorem uses only the separated finite-type complex scheme, the bound of one on its Krull dimension and a closed subscheme. It supplies smooth sheets and gives geometric formulas for both filtrations on the original relative Betti group in degree one.

Membership in the first Hodge step is equivalent to the existence of a unique lift to the enlarged marking together with a unique list of logarithmic coefficients. On each smooth sheet the pullback of the lift is represented by actual integrals of algebraic differentials with only logarithmic poles on its projective boundary. This criterion holds with any algebraic presentation of each compactification. The uniqueness concerns the cohomology lift and its coefficients.

</details>

<a name="perioddelignecurveweights"></a>

<details>
<summary>The two geometric weights in degree one · <code>PeriodDeligneCurveWeights</code></summary>

[Lean source](../PeriodDeligneCurveWeights.lean)

`SharpPeriods.DeligneCurveWeights.verified` proves `Claims`. The zeroth weight subspace is the kernel of restriction to the unmarked active smooth components. The first consists of classes whose restriction on every such component comes from its projective completion. The joint restriction is surjective and is an isomorphism in degrees above one. The formulas hold for every compatible smooth presentation.

</details>

<a name="perioddelignecurveresidues"></a>

<details>
<summary>Weight two and the punctures of each sheet · <code>PeriodDeligneCurveResidues</code></summary>

[Lean source](../PeriodDeligneCurveResidues.lean)

`SharpPeriods.DeligneCurveResidues.verified` proves `Claims`. On relative first cohomology of an algebraic curve the map to all zero-sum meridian periods is onto, with kernel the weight-one step. The codimension is the sum over the active sheets of the number of deleted points minus one, truncated below at zero. It vanishes precisely when each sheet has at most one puncture.

</details>

## Replacing a moving marking

On a dense open of each integral site, a [finite étale replacement](#perioddelignemarkedreduction) can have exactly the same marked complex points. For integral curves, [separate out the case of fully marked fibers](#perioddeligneintegralmarks). Then [compare the original and replacement pairs](#perioddelignemarkedarrows) on the common base.

<a name="perioddelignemarkedmodel"></a>

<details>
<summary>Intrinsic structures for finite marked subsets · <code>PeriodDeligneMarkedModel</code></summary>

[Lean source](../PeriodDeligneMarkedModel.lean)

`Eligible A` asks that the geometric fibers be smooth integral projective curves or projective spaces, and that each marked set of complex points be finite. `mixed A k` uses the intrinsic mixed Hodge structure on the original complex fiber relative to that finite subset. It does not use the multiplicities, smoothness or flatness of the marking. With the hypotheses of the ordinary two-term comparison, `agrees` identifies the two constructions.

`DeligneMarkedModel.verified` proves exact equality on each restricted fiber between this intrinsic construction and the transfer from the original fiber. It uses the scheme isomorphism, functoriality of the reduced marking and strictness. The restriction is to a smooth affine base supporting the topological family.

</details>

<a name="perioddelignemarkedfiber"></a>

<details>
<summary>Mixed flags on marked projective fibers · <code>PeriodDeligneMarkedFiber</code></summary>

[Lean source](../PeriodDeligneMarkedFiber.lean)

For the absolute geometries covered by `DeligneProfiles.Profile`, the intrinsic relative Betti filtrations under any finite marking meet the weight and cup criteria in degree one. In every other degree, the kernel vanishes and the terminal polarization has rank at most one. Both assertions transfer across arbitrary pair isomorphisms preserving the filtrations. The bound on degree-zero cohomology supplies paths between the marked points.

For a family with the stated variation on its whole base, the system in degree one needs the covering property of the marking. Each of the other degrees automatically satisfies both boundary conditions. The construction applies to arbitrary regular realizations of the actual connection.

The closed audit statement is `SharpPeriods.DeligneMarkedFiber.verified`.

</details>

<a name="perioddelignemarkdichotomy"></a>

<details>
<summary>Whole and finite markings · <code>PeriodDeligneMarkDichotomy</code></summary>

[Lean source](../PeriodDeligneMarkDichotomy.lean)

`SharpPeriods.DeligneMarkDichotomy.verified` proves `Claims`. On every integral affine site of a smooth family of proper integral curves, there is a principal open where either all complex fibers are entirely marked or all markings are finite. The same alternative holds on further principal restrictions. The proof uses openness of the smooth projection and finiteness of proper closed subsets of each curve.

</details>

<a name="perioddelignequasifinite"></a>

<details>
<summary>Finite complex fibers on integral affines · <code>PeriodDeligneQuasiFinite</code></summary>

[Lean source](../PeriodDeligneQuasiFinite.lean)

`SharpPeriods.DeligneQuasiFinite.verified` gives a nonzero denominator over which the morphism of integral affine schemes is finite étale. The hypothesis tests only the cardinality of each complex fiber. Smaller nonempty principal opens retain the conclusion.

A transcendental coordinate would induce a dominant map to the relative affine line. Constructibility puts a principal open in its image. A closed point of that open gives a base fiber with lifts of all but finitely many complex numbers, contradicting finiteness. The dominant case then uses separability and clearing denominators. The other components vanish after restriction.

</details>

<a name="perioddelignemarkedsites"></a>

<details>
<summary>Simultaneous restriction of the marking · <code>PeriodDeligneMarkedSites</code></summary>

[Lean source](../PeriodDeligneMarkedSites.lean)

`DeligneMarkedSites.verified` partitions every finite-type complex scheme into disjoint integral affine sites. Given a map to an integral finite-type affine base with finite fibers on complex points, one common principal restriction makes every site finite étale over the restricted base. `cover` and `disjoint` verify that the restricted sites partition the entire underlying Zariski space of the restricted scheme. The scheme can have nilpotents, whose structure the sites need not retain.

</details>

<a name="perioddelignemarkedsum"></a>

<details>
<summary>A finite étale marking with the same complex points · <code>PeriodDeligneMarkedSum</code></summary>

[Lean source](../PeriodDeligneMarkedSum.lean)

`DeligneMarkedSum.verified` takes a separated map from a finite-type complex scheme to an integral affine finite-type base. Finiteness of the fibers is tested on complex points. On a nonempty principal restriction and every smaller nonempty principal restriction, there is a surjective closed immersion into the restricted source with finite étale composite to the restricted base.

The construction uses a disjoint union of localized integral affine sites. The immersion is surjective on the whole Zariski space and gives exactly the same complex points. The claim concerns a new closed subscheme on the restricted base. Multiplicities in the original family can prevent the original map from itself becoming étale.

</details>

<a name="perioddelignemarkedreduction"></a>

<details>
<summary>Étale replacement over each integral base site · <code>PeriodDeligneMarkedReduction</code></summary>

[Lean source](../PeriodDeligneMarkedReduction.lean)

`DeligneMarkedReduction.verified` produces a smaller nonempty principal open of every integral site of the finite-type affine base, on which the marked locus of an eligible separated pair admits a finite étale replacement. `Data.real` is equality of the complex point sets inside the restricted ambient scheme. The new closed immersion can change the scheme structure of the boundary. The finite marked fibers can have different sizes on different sites.

</details>

<a name="perioddelignemultiplemarks"></a>

<details>
<summary>Simultaneous reduction of algebraic markings · <code>PeriodDeligneMultipleMarks</code></summary>

[Lean source](../PeriodDeligneMultipleMarks.lean)

`SharpPeriods.DeligneMultipleMarks.verified` proves `Claims`. For any finite list of smooth families of proper integral curves, every integral affine site has a relatively open subsite where each marking either fills every fiber or has a finite étale model with the same complex points. The original markings may collide, have nilpotents or contain entire fibers.

</details>

<a name="perioddeligneintegralmarks"></a>

<details>
<summary>Reduction of arbitrary closed markings on integral curve fibers · <code>PeriodDeligneIntegralMarks</code></summary>

[Lean source](../PeriodDeligneIntegralMarks.lean)

`SharpPeriods.DeligneIntegralMarks.verified` proves `Claims`. Over an integral site, a finite list of separated smooth families of relative dimension one with integral complex fibers admits a dense shrink where each marking either fills its fibers or has a finite étale replacement giving the same complex locus. The families may be nonproper.

</details>

<a name="perioddelignepushout"></a>

<details>
<summary>Affine pushouts on a scheme pair · <code>PeriodDelignePushout</code></summary>

[Lean source](../PeriodDelignePushout.lean)

`SharpPeriods.DelignePushout.verified` shows that a diagram of affine pushouts gives Cartesian maps on complex points, including continuous lifting over arbitrary parameter spaces. For a surjective change of base the kernel on each ring is generated by the base kernel. The second part supplies the pushouts from actual Cartesian maps of algebraic pairs with inverse-image covers. These conclusions need no Hodge hypotheses.

</details>

<a name="perioddelignemarkedarrows"></a>

<details>
<summary>Transfer to the original pair · <code>PeriodDeligneMarkedArrows</code></summary>

[Lean source](../PeriodDeligneMarkedArrows.lean)

Two changes of base and an intervening replacement of the marking give an isomorphic family of topological relative pairs over the final base. The scheme map of the ambient fibers preserves both intrinsic filtrations and is horizontal for actual path transport. `DeligneMarkedArrows.verified` transfers existence of the algebraic mixed system, including parallel integral graded polarizations, from the finite étale model to the original pair on the same final base. It transfers both boundary conditions if they hold for that model. The two support conditions concern topological transport.

</details>

<a name="perioddelignemarkedmotion"></a>

<details>
<summary>Moving finite marks and graded polarizations · <code>PeriodDeligneMarkedMotion</code></summary>

[Lean source](../PeriodDeligneMarkedMotion.lean)

For a covering of the base by the marked locus, homotopy lifting on the relative path cylinder produces a labeling that follows each marked point. This construction allows permutation monodromy. The endpoint coordinates transport by the induced permutation, so the positive integral polarization of the weight-zero grade is preserved by actual Betti transport.

The system theorem combines this construction with the upper cup polarization for a supplied degree-one geometric variation. It requires finite marks that can be joined inside the ambient fiber, equality of the bottom weight with the kernel of forgetting the marks, and the upper cup and rank conditions of `DeligneCupLine.Upper`. It supplies a single graded system with compatible flags for every regular shifted algebraic realization. Boundary admissibility of mixed extensions is a separate condition.

The closed audit statement is `SharpPeriods.DeligneMarkedMotion.verified`.

</details>

## Proper curve families and singular presentations

For smooth proper integral fibers, the [stratified variation theorem](#perioddelignesmoothcurvevariations) allows arbitrary algebraic markings. For singular fibers, check the [hypotheses on the smooth presenting families](#perioddelignecurvefamilydescent). In degree one, [admissibility for a locally isotrivial ambient family](#perioddelignemarkedadmissibility) follows by tracking the moving marks after base change.

<a name="perioddeligneprojectivevariation"></a>

<details>
<summary>Stratified variations with finite étale marking · <code>PeriodDeligneProjectiveVariation</code></summary>

[Lean source](../PeriodDeligneProjectiveVariation.lean)

Let a smooth separated family over a finite-type affine complex base have fibers satisfying `DeligneProfiles.Profile`. Let the marking be closed in the family and finite étale over the base. The ambient scheme has finite type over the complex numbers.

Given any degree bound, `result` supplies one partition of the entire original base. On each smooth integral affine piece, the intrinsic original fiber filtrations transfer to the actual scheme fibers of the restricted family. They form a graded-polarized mixed system on the relative Betti lattice, with algebraic transverse flags in every regular shifted realization. Degree one has weights zero and one. All other prescribed degrees have a single weight and satisfy both boundary conditions. The theorem leaves boundary admissibility of the mixed extension in degree one open.

The closed audit statement is `SharpPeriods.DeligneProjectiveVariation.verified`.

</details>

<a name="perioddeligneprojectivecurves"></a>

<details>
<summary>All smooth integral projective curves with moving finite étale marks · <code>PeriodDeligneProjectiveCurves</code></summary>

[Lean source](../PeriodDeligneProjectiveCurves.lean)

Over a finite-type affine complex base, consider a smooth separated family of relative dimension one with projective integral geometric fibers and finite étale closed marking. The total space has finite type. Projectivity is the existence of a closed immersion into projective space and no presentation or genus bound is required. The input contains no Hodge hypothesis.

For every degree bound, one finite stratification works simultaneously for the indicated degrees. The partition covers the original base. On the restricted families it gives the canonical mixed system of the original fiber cohomology, with parallel grade polarizations, transverse algebraic flags and the integral Betti comparison. It treats every regular shifted realization.

Only degree one can carry a mixed extension. The theorem gives both boundary conditions there as well whenever each fiber has at most one marked point or zero absolute degree-one cohomology. Projective spaces of unrestricted dimension with finite étale markings are included. For general marked curves with a mixed extension the degree-one result gives the graded-polarized variation and leaves its boundary conditions separate.

The closed audit statement is `SharpPeriods.DeligneProjectiveCurves.verified`.

</details>

<a name="perioddelignereducedsystems"></a>

<details>
<summary>Smooth projective curves with arbitrary finite markings · <code>PeriodDeligneReducedSystems</code></summary>

[Lean source](../PeriodDeligneReducedSystems.lean)

`DeligneReducedSystems.verified` constructs one finite stratification for all degrees up to any given bound. The base is affine of finite type and the separated ambient family is smooth with smooth integral projective curves or projective spaces as geometric fibers. The closed marking need only be finite on each complex fiber. It may be nonreduced, ramified, vertical, or change cardinality.

Each piece gives graded-polarized integral systems on the restricted original pair. Their filtrations are the intrinsic ones on its original complex fibers. The associated algebraic steps are transverse for every regular realization. The assertions in `Conclusion` include both boundary conditions outside degree one. They also hold in degree one if each fiber has at most one marked point or vanishing absolute first cohomology. `OverSite` retains the finite étale model and an implication transferring degree-one admissibility from that model. The theorem by itself does not prove the latter hypothesis for arbitrary moving curves.

</details>

<a name="perioddelignecurvefamilies"></a>

<details>
<summary>Comparison with the marked projective model · <code>PeriodDeligneCurveFamilies</code></summary>

[Lean source](../PeriodDeligneCurveFamilies.lean)

`SharpPeriods.DeligneCurveFamilies.verified` proves `Claims`. Smooth proper integral curve fibers with finite marking recover the structure obtained by ordinary relative de Rham integration. On a restriction with a finite étale replacement for the marking, variation and admissibility of the replacement descend to the original system on that restriction. Agreement of the two markings on complex points suffices.

</details>

<a name="perioddelignesmoothcurvevariations"></a>

<details>
<summary>Arbitrary algebraic markings on smooth proper curve families · <code>PeriodDeligneSmoothCurveVariations</code></summary>

[Lean source](../PeriodDeligneSmoothCurveVariations.lean)

`SharpPeriods.DeligneSmoothCurveVariations.verified` proves `Claims`. A finite list of separated smooth families with proper integral curve fibers over a finite-type complex affine base admits one finite partition into smooth affine locally closed pieces. On each piece the intrinsic cohomology in every degree has a graded-polarizable variation. Boundary admissibility holds outside degree one, and in all degrees for each smooth-locally isotrivial projection. No condition of finiteness, smoothness or flatness is imposed on the closed markings.

</details>

<a name="perioddelignemarkedadmissibility"></a>

<details>
<summary>Admissible variations for isotrivial curves with arbitrary finite markings · <code>PeriodDeligneMarkedAdmissibility</code></summary>

[Lean source](../PeriodDeligneMarkedAdmissibility.lean)

`DeligneMarkedAdmissibility.verified` supplies graded-polarized systems satisfying both disc boundary conditions on one stratification for all degrees up to the requested bound. The smooth separated curve family admits local product trivializations by smooth quasi-compact base maps that jointly cover all scheme points. The closed marking is arbitrary with finite complex fibers. The theorem allows collisions, changes of cardinality, and nilpotents.

The singular version applies under the simultaneous finite modification of `DeligneReducedModification`, with these local product trivializations on the source. Both the filtrations and the resulting variation are on the original family restricted to the strata. The proof uses the moving-point boundary theorem on the finite étale replacement and the horizontal integral map of pairs.

</details>

<a name="perioddelignefamilymodel"></a>

<details>
<summary>Mixed structures on families with a finite modification · <code>PeriodDeligneFamilyModel</code></summary>

[Lean source](../PeriodDeligneFamilyModel.lean)

A presentation enlarges the original marked locus to a closed set that is finite in each fiber. A finite morphism from a second family has unique lifts outside this locus. Its marking is the full inverse image. The structure on the original separated pair is defined on every fiber by integral excision followed by the map forgetting the added marks. The second family must have the pure absolute comparisons of `PureAt` on its ambient and marked fibers.

Positive-degree cohomology of the original pair is a strict quotient of the cohomology on the modification. The intermediate pair includes the enlarged marking. On any supported smooth stratum for all three pairs, an admissible or graded-polarized source variation yields the corresponding variation on the original pair. The theorem `Presentation.independent` identifies two such constructions whenever there is a comparison between the modifications over each fiber. A common refinement also suffices by transitivity.

The closed audit statement is `SharpPeriods.DeligneFamilyModel.verified`.

</details>

<a name="perioddelignenaturalfamily"></a>

<details>
<summary>Canonical comparison in families of finite modifications · <code>PeriodDeligneNaturalFamily</code></summary>

[Lean source](../PeriodDeligneNaturalFamily.lean)

`SharpPeriods.DeligneNaturalFamily.verified` proves `Claims` for separated families with simultaneous presentations by finite modifications in `DeligneFamilyModel`. The smooth models have integral projective curve or projective space fibers with finite markings. The empty projective space is allowed.

Every map of the original pairs over the base preserves the mixed structures on the cohomology of every original fiber. Two presentations give exactly equal structures, including the same weight and Hodge filtrations. No maps between the presentations are inputs. This comparison holds on the original base. Algebraic variation and admissibility on strata have separate hypotheses in [`PeriodDeligneReducedModification`](#perioddelignereducedmodification) and [`PeriodDeligneMarkedAdmissibility`](#perioddelignemarkedadmissibility).

</details>

<a name="perioddelignesingularvariation"></a>

<details>
<summary>Mixed variations of singular pairs with moving projective modifications · <code>PeriodDeligneSingularVariation</code></summary>

[Lean source](../PeriodDeligneSingularVariation.lean)

An input presentation consists of a finite morphism from a smooth separated family, an enlarged closed marking finite on each geometric fiber of the separated original family, uniqueness of lifts away from this marking and equality of the source marking with its full inverse image. The source marking is finite étale over the base. The ambient source fibers are arbitrary smooth integral projective curves or projective spaces. No smoothness of the original family and no Hodge input on either family are required.

For every prescribed degree bound a simultaneous finite partition covers the original affine base. The theorem identifies the algebraic transverse flags and parallel graded polarizations on each restricted family with the fiberwise excision and integration construction. Both boundary conditions hold outside degree one. In degree one they hold whenever the modified family satisfies them, including the automatic case of at most one source mark or zero absolute degree-one cohomology in each source fiber. The general mixed boundary extension is a separate input.

Existence of the finite modification with such a marked inverse image is a geometric hypothesis. The result concerns this class of singular families. `DeligneFamilyModel.Presentation.independent` proves agreement for modifications admitting a common comparison.

The closed audit statement is `SharpPeriods.DeligneSingularVariation.verified`.

</details>

<a name="perioddelignereducedmodification"></a>

<details>
<summary>Simultaneous finite modifications with arbitrary finite exceptional markings · <code>PeriodDeligneReducedModification</code></summary>

[Lean source](../PeriodDeligneReducedModification.lean)

`DeligneReducedModification.verified` applies to a separated family admitting a simultaneous finite modification by a smooth separated family of smooth integral projective curves or projective spaces. The enlarged marking is finite on each complex fiber. Outside this enlargement every complex point must have a unique lift. The source marking is its inverse image. No flatness, reducedness or étaleness of either marking is assumed.

On one finite stratification, the conclusions concern the cohomology of the restricted original pair, with the two filtrations constructed on its original singular fibers. The graded polarizations are integral and parallel. Both boundary conditions are proved outside degree one. In degree one they pass from the source pair, which has the further criterion of `DeligneReducedSystems`. The comparison theorem `independent` assumes fiberwise scheme maps between the modifications commuting over the target.

</details>

<a name="perioddeligneintrinsicfamilies"></a>

<details>
<summary>Intrinsic variation on proper curve families · <code>PeriodDeligneIntrinsicFamilies</code></summary>

[Lean source](../PeriodDeligneIntrinsicFamilies.lean)

`SharpPeriods.DeligneIntrinsicFamilies.verified` proves `Claims`. The two conclusions use the original relative cohomology and its integral lattice on every complex fiber. The structures are uniquely characterized by agreement with every finite modification by a smooth curve with smooth projective completion. In the smooth family theorem the fibers are proper and integral, and markings need only have finite support on every fiber. The singular family theorem assumes a simultaneous finite modification with a smooth family of proper integral curves as source. There is no projective embedding in either hypothesis.

Each prescribed finite range of degrees admits a common stratification giving a variation with parallel graded polarizations and Griffiths transversality. Both boundary conditions hold away from degree one. The assertion of both conditions in all degrees uses local isotriviality of the smooth ambient family. The stratifications and transport are those of the original pairs.

</details>

<a name="perioddelignemultiplemodel"></a>

<details>
<summary>Pullbacks along several geometric sources · <code>PeriodDeligneMultipleModel</code></summary>

[Lean source](../PeriodDeligneMultipleModel.lean)

`SharpPeriods.DeligneMultipleModel.verified` proves `Claims`. After enlargement of the target marking by finitely many points on each fiber, suppose the disjoint union of the sources gives unique lifts outside that marking. For a finite family of proper integral sources with the inverse image markings, the pullbacks are jointly injective in positive degrees on the enlarged relative cohomology. Forgetting the additional points is surjective onto the original relative cohomology.

</details>

<a name="perioddeligneunmarkeddescent"></a>

<details>
<summary>Constructing auxiliary marked families · <code>PeriodDeligneUnmarkedDescent</code></summary>

[Lean source](../PeriodDeligneUnmarkedDescent.lean)

`SharpPeriods.DeligneUnmarkedDescent.verified` proves `Claims`. It suffices to give maps of ambient families and an algebraic exceptional set that adds only finitely many new marked points on each fiber. Unique lifting off the resulting set, smoothness of the source projections and proper integral source curves give stratified variation. The enlarged marking and all source markings are constructed from closed supports. The isotriviality criterion for boundary admissibility remains available.

</details>

<a name="perioddelignecurvefamilydescent"></a>

<details>
<summary>Intrinsic variation through singular presentations · <code>PeriodDeligneCurveFamilyDescent</code></summary>

[Lean source](../PeriodDeligneCurveFamilyDescent.lean)

`SharpPeriods.DeligneCurveFamilyDescent.verified` proves `Claims`. A separated family of curves with the [geometric presentation](#perioddelignemultiplemodel) by smooth proper integral curve families admits a finite smooth affine stratification on which the intrinsic cohomology of the original fibers varies in every degree. Both boundary conditions hold except possibly in degree one. They also hold there if the presenting projections are smooth-locally isotrivial. The proof uses the canonical filtered maps on curve pairs and simultaneous stratification of the sources.

</details>

<a name="perioddeligneprojectivesources"></a>

<details>
<summary>Variation through projective cohomological sources · <code>PeriodDeligneProjectiveSources</code></summary>

[Lean source](../PeriodDeligneProjectiveSources.lean)

`SharpPeriods.DeligneProjectiveSources.verified` proves `Claims`. On each presenting curve, surjectivity in positive degrees from a smooth proper curve family suffices for variation on the original singular family. The comparison uses regular maps of pairs. Isotriviality of the projective families implies admissibility on the strata.

</details>

<a name="perioddeligneopenfamilies"></a>

<details>
<summary>Compactification of the scheme fibers · <code>PeriodDeligneOpenFamilies</code></summary>

[Lean source](../PeriodDeligneOpenFamilies.lean)

`SharpPeriods.DeligneOpenFamilies.verified` proves `Claims`. For an open family in a smooth family of proper integral curves, a finite complement on each complex fiber gives an actual compactification there. Closing the original algebraic marking in the total compactifying family induces the same marking on the open part. Its marked fibers are finite whenever the original marking does not fill the fiber.

</details>

<a name="perioddelignecurvesources"></a>

<details>
<summary>Compactification and higher relative cohomology · <code>PeriodDeligneCurveSources</code></summary>

[Lean source](../PeriodDeligneCurveSources.lean)

`SharpPeriods.DeligneCurveSources.verified` proves `Claims`. For a family embedded as an open subfamily of smooth integral projective curves with finitely many omitted points on each complex fiber, take the closure of the marking in the compactification. Its relative cohomology surjects onto the original marked cohomology in every degree at least two.

</details>

<a name="perioddeligneonepuncture"></a>

<details>
<summary>Open families with at most one point missing · <code>PeriodDeligneOnePuncture</code></summary>

[Lean source](../PeriodDeligneOnePuncture.lean)

`SharpPeriods.DeligneOnePuncture.verified` proves `Claims`. For an open subfamily of a smooth family of proper integral curves, at most one missing point in each ambient fiber suffices for intrinsic graded-polarizable variation in every degree on a common stratification. The puncture may move or be absent. The closed marking is arbitrary. Boundary admissibility holds outside degree one, and there as well if the compactifying family is smooth-locally isotrivial.

</details>

## Moving marks on a fixed open curve

Follow a [period of a logarithmic form](#perioddeligneopenperiodrows) along a moving endpoint. The [two boundary tests](#perioddelignemarkedopenlimits) use the limiting ranks after logarithmic correction and the action of the residue on the weights. An [ordering cover](#perioddeligneorderedopencurves) handles permutation of finite étale marks.

<a name="perioddeligneopenmarking"></a>

<details>
<summary>Intrinsic mixed structures for fixed open curves · <code>PeriodDeligneOpenMarking</code></summary>

[Lean source](../PeriodDeligneOpenMarking.lean)

`SharpPeriods.DeligneOpenMarking.verified` proves `Claims`. The intrinsic relative structure transports through a marking isomorphism. Weight zero is the endpoint space. Higher weights are read on the fixed absolute cohomology, where the projection commutes with travel.

</details>

<a name="perioddeligneanalyticcoordinates"></a>

<details>
<summary>Complex probes in curve coordinates · <code>PeriodDeligneAnalyticCoordinates</code></summary>

[Lean source](../PeriodDeligneAnalyticCoordinates.lean)

`SharpPeriods.DeligneAnalyticCoordinates.verified` proves `Claims`. Scheme regular functions and the coordinates of the curve atlas evaluate holomorphically along algebraic bundle probes.

</details>

<a name="perioddelignelogbranch"></a>

<details>
<summary>Logarithmic primitives on the universal cover · <code>PeriodDeligneLogBranch</code></summary>

[Lean source](../PeriodDeligneLogBranch.lean)

`SharpPeriods.DeligneLogBranch.verified` proves `Claims`. A nonzero meromorphic argument factors into a power of the parameter and a unit. This gives an explicit logarithm on the deep upper half-plane and computes its increments there.

</details>

<a name="perioddelignelogtrace"></a>

<details>
<summary>Integrated logarithmic differentials along an arc · <code>PeriodDeligneLogTrace</code></summary>

[Lean source](../PeriodDeligneLogTrace.lean)

`SharpPeriods.DeligneLogTrace.verified` proves `Claims`. A logarithmic differential pulled back along the indicated algebraic arc has local increments given by a holomorphic term and a constant times the logarithmic parameter. The constant vanishes for a regular differential.

</details>

<a name="perioddelignetracedmotion"></a>

<details>
<summary>Period coordinates of moving marked points · <code>PeriodDeligneTracedMotion</code></summary>

[Lean source](../PeriodDeligneTracedMotion.lean)

`SharpPeriods.DeligneTracedMotion.verified` proves `Claims`. Under the stated transport law, the period row along a meromorphic disc has a holomorphic part and an explicit logarithmic correction in the endpoint subspace.

</details>

<a name="perioddelignelinearlog"></a>

<details>
<summary>Deck transformations on a two-step unipotent block · <code>PeriodDeligneLinearLog</code></summary>

[Lean source](../PeriodDeligneLinearLog.lean)

`SharpPeriods.DeligneLinearLog.verified` proves `Claims`. The normalized matrix logarithm acts on a length-two Jordan chain by the explicit divided deck difference. The proof uses a rectangular intertwiner and also computes the exponential for all times.

</details>

<a name="perioddeligneloglimits"></a>

<details>
<summary>Correcting expansions on ramified discs · <code>PeriodDeligneLogLimits</code></summary>

[Lean source](../PeriodDeligneLogLimits.lean)

`SharpPeriods.DeligneLogLimits.verified` proves `Claims`. The normalized canonical frame removes the logarithmic term from the moving period rows. The identities give meromorphic coordinates and an inclusion of the moving span in the limiting span plus an endpoint subspace.

</details>

<a name="perioddeligneopenperiodrows"></a>

<details>
<summary>Algebraicity of logarithmic relative periods · <code>PeriodDeligneOpenPeriodRows</code></summary>

[Lean source](../PeriodDeligneOpenPeriodRows.lean)

`SharpPeriods.DeligneOpenPeriodRows.verified` proves `Claims`. For distinct algebraically moving marked points on a fixed compactified curve, the integrated logarithmic differential gives an algebraic section in every regular realization. The proof uses actual path transport and meromorphic disc tests.

</details>

<a name="perioddeligneopengenerators"></a>

<details>
<summary>Frames from logarithmic differentials · <code>PeriodDeligneOpenGenerators</code></summary>

[Lean source](../PeriodDeligneOpenGenerators.lean)

`SharpPeriods.DeligneOpenGenerators.verified` proves `Claims`. Choose bases on the fixed absolute cohomology and lift them by logarithmic integration. They span the corresponding relative intersections with the Hodge step and have zero logarithmic correction through weight one.

</details>

<a name="perioddeligneopenpolarizations"></a>

<details>
<summary>Transport of integral graded polarizations · <code>PeriodDeligneOpenPolarizations</code></summary>

[Lean source](../PeriodDeligneOpenPolarizations.lean)

`SharpPeriods.DeligneOpenPolarizations.verified` proves `Claims`. A system with ordinary Hodge and weight subbundles, fiberwise polarizations and the stated transport properties admits parallel integral polarizations on its graded pieces.

</details>

<a name="perioddelignemarkedopenvariation"></a>

<details>
<summary>Graded-polarized variation of moving marked points · <code>PeriodDeligneMarkedOpenVariation</code></summary>

[Lean source](../PeriodDeligneMarkedOpenVariation.lean)

`SharpPeriods.DeligneMarkedOpenVariation.verified` proves `Claims`. For a fixed punctured smooth curve and a compatible marking isomorphism with distinct algebraic labels, the intrinsic structure on relative degree-one cohomology is realized on the whole smooth base, with weights zero through two. All intersections are algebraic subbundles.

</details>

<a name="perioddelignemarkedopenlimits"></a>

<details>
<summary>Admissibility with moving marks on a fixed open curve · <code>PeriodDeligneMarkedOpenLimits</code></summary>

[Lean source](../PeriodDeligneMarkedOpenLimits.lean)

`SharpPeriods.DeligneMarkedOpenLimits.verified` proves `Claims`. For the full marked degree-one system, the limiting intersection ranks agree with the generic ranks on every meromorphic disc. The residue kills weight one and has image in weight zero. The actual ramified monodromy therefore has a relative monodromy filtration. The theorem applies on the whole smooth base when the labels and the marking isomorphism are given.

</details>

<a name="perioddeligneorderedopencurves"></a>

<details>
<summary>Finite étale markings on a fixed open curve · <code>PeriodDeligneOrderedOpenCurves</code></summary>

[Lean source](../PeriodDeligneOrderedOpenCurves.lean)

`SharpPeriods.DeligneOrderedOpenCurves.verified` proves `Claims`. Degree-one cohomology of a stable product with a fixed smooth curve and finite étale marking is admissible on the whole connected smooth base. A surjective proper étale ordering cover supplies distinct labels. The scheme comparison derives the required marking isomorphism and identifies the actual intrinsic flags.

</details>

<a name="perioddeligneopencurvesystems"></a>

<details>
<summary>Degree one after reducing a moving closed marking · <code>PeriodDeligneOpenCurveSystems</code></summary>

[Lean source](../PeriodDeligneOpenCurveSystems.lean)

`SharpPeriods.DeligneOpenCurveSystems.verified` proves `Claims`. On a smooth connected principal refinement of a site with a reduced marking model, the original fixed-curve family has an admissible system of weights zero through two. The proof transfers both flags through the comparison with the reduced model.

</details>

<a name="perioddeligneopencurvestrata"></a>

<details>
<summary>Moving marks on curves of weights zero and one · <code>PeriodDeligneOpenCurveStrata</code></summary>

[Lean source](../PeriodDeligneOpenCurveStrata.lean)

`SharpPeriods.DeligneOpenCurveStrata.verified` proves `Claims`. Suppose the absolute first cohomology of a fixed separated algebraic curve has no weight-two part. For any product family with this ambient curve and arbitrary moving closed algebraic marking, the intrinsic relative cohomology gives admissible variations in all degrees on a common smooth affine stratification. The weight condition is equivalent to at most one deleted point per normalized component.

</details>

<a name="perioddeligneopencurveproducts"></a>

<details>
<summary>Simultaneous variation for fixed smooth open curves · <code>PeriodDeligneOpenCurveProducts</code></summary>

[Lean source](../PeriodDeligneOpenCurveProducts.lean)

`SharpPeriods.DeligneOpenCurveProducts.verified` proves `Claims`. For any finite collection of products with smooth compactifiable curves over a finite-type affine base, and arbitrary closed algebraic markings, one stratification gives admissible intrinsic systems in every degree. The proof treats degree one by logarithmic integration and higher degrees by the compactifications.

</details>

## Tests and common strata for curve families

The [criterion using smooth affine tests](#perioddelignecurvepointtests) ranges over scheme points, including generic points. [Multisections](#perioddelignecurvemultisections) carry the test back to an open subset of the base. [Simultaneous stratification](#perioddelignejointcurvestrata) gives a common partition for finitely many systems.

<a name="perioddelignecurvebase"></a>

<details>
<summary>Intrinsic curve structures under change of base · <code>PeriodDeligneCurveBase</code></summary>

[Lean source](../PeriodDeligneCurveBase.lean)

`SharpPeriods.DeligneCurveBase.verified` proves `Claims`. For separated finite-type families with fibers of dimension at most one, the mixed structure on each restricted fiber equals the original one transported through the fiber isomorphism. Algebraic maps of pairs between families or their restrictions preserve the two filtrations.

</details>

<a name="perioddelignefibersystems"></a>

<details>
<summary>Intrinsic curve cohomology under base change · <code>PeriodDeligneFiberSystems</code></summary>

[Lean source](../PeriodDeligneFiberSystems.lean)

`SharpPeriods.DeligneFiberSystems.verified` proves `Claims`. For separated families with fibers of dimension at most one on a smooth base, the relative mixed structures commute with the indicated stable base changes. Admissibility descends through surjective proper étale base changes. The system is on the actual scheme-theoretic fibers.

</details>

<a name="perioddelignecurvelocalization"></a>

<details>
<summary>Identification under successive affine restrictions · <code>PeriodDeligneCurveLocalization</code></summary>

[Lean source](../PeriodDeligneCurveLocalization.lean)

`SharpPeriods.DeligneCurveLocalization.verified` proves `Claims`. The canonical scheme isomorphism between the successive and composite base changes induces an isomorphism of relative Betti cohomology respecting both intrinsic curve filtrations. It transfers admissibility to the family obtained by the single composite restriction.

</details>

<a name="perioddelignecurvetransfer"></a>

<details>
<summary>Ascent and trace for systems on curve families · <code>PeriodDeligneCurveTransfer</code></summary>

[Lean source](../PeriodDeligneCurveTransfer.lean)

`SharpPeriods.DeligneCurveTransfer.verified` proves `Claims`. The intrinsic mixed systems of separated families with fibers of dimension at most one ascend between the indicated smooth affine tests of the original pair. They descend through a surjective proper étale test. Both directions use actual scheme base changes.

</details>

<a name="perioddelignemultisections"></a>

<details>
<summary>Finite étale multisections over a dense principal open · <code>PeriodDeligneMultisections</code></summary>

[Lean source](../PeriodDeligneMultisections.lean)

`SharpPeriods.DeligneMultisections.verified` proves `Claims`. Given a finite-type map of affine complex schemes meeting the generic point of an integral base, the theorem constructs a smooth affine test space mapping to the source and finite étale surjectively to a smooth nonempty principal open in the base. It specializes an arbitrary maximal ideal in the generic fiber.

</details>

<a name="perioddelignecurvemultisections"></a>

<details>
<summary>Descent of admissibility from dominant tests · <code>PeriodDeligneCurveMultisections</code></summary>

[Lean source](../PeriodDeligneCurveMultisections.lean)

`SharpPeriods.DeligneCurveMultisections.verified` proves `Claims`. A smooth algebraic test carrying the intrinsic systems above the generic point of each relevant affine integral site of the base suffices for a single smooth stratification in all degrees. The proof uses actual finite étale multisections, without any flatness requirement on the initial test map.

</details>

<a name="perioddelignecurvepointtests"></a>

<details>
<summary>Equivalent local and stratified criteria for curve families · <code>PeriodDeligneCurvePointTests</code></summary>

[Lean source](../PeriodDeligneCurvePointTests.lean)

`SharpPeriods.DeligneCurvePointTests.verified` proves `Claims`. For a separated algebraic family with fibers of dimension at most one, it suffices to find smooth affine admissible tests above every scheme point. The equivalence uses the scheme points of the entire base, including generic points of all closed subvarieties. The conclusions refer to the original pair on each smooth stratum.

</details>

<a name="perioddelignecurvevariationrange"></a>

<details>
<summary>All degrees on one stratum · <code>PeriodDeligneCurveVariationRange</code></summary>

[Lean source](../PeriodDeligneCurveVariationRange.lean)

`SharpPeriods.DeligneCurveVariationRange.verified` proves `Claims`. Degrees one and two suffice to prove intrinsic variation on a curve stratum. Degree zero is a finite Betti system of type (0,0) and cohomology above degree two vanishes. The zero system satisfies both boundary conditions on any weight interval.

</details>

<a name="perioddelignejointcurvestrata"></a>

<details>
<summary>Simultaneous systems for finite collections of pairs · <code>PeriodDeligneJointCurveStrata</code></summary>

[Lean source](../PeriodDeligneJointCurveStrata.lean)

`SharpPeriods.DeligneJointCurveStrata.verified` proves `Claims`. If each relative curve system is admissible on its own algebraic stratification, one finite smooth stratification works for them all. The multisection and ascent results provide common refinements satisfying auxiliary selectable conditions.

</details>

## Fixed curves, isotrivial families and varying quotients

Start with [a fixed ambient curve](#perioddelignecurvestratification) and arbitrary moving marks. The [isotrivial case](#perioddeligneisotrivialpairs) uses jointly surjective base changes that make the ambient family a product. For [varying quotients](#perioddelignecurvequotients), the proper maps from the isotrivial sources must together give unique lifts outside the marking and finitely many extra points per fiber.

<a name="perioddeligneproductgeometry"></a>

<details>
<summary>Maps between product families · <code>PeriodDeligneProductGeometry</code></summary>

[Lean source](../PeriodDeligneProductGeometry.lean)

`SharpPeriods.DeligneProductGeometry.verified` proves `Claims`. A map of ambient varieties induces a Cartesian map of families under algebraic trivializations. Its complex image is the inverse image of the ambient complex image. Open immersions and finite maps are preserved.

</details>

<a name="perioddeligneproductsheets"></a>

<details>
<summary>A normalization presentation for constant curves · <code>PeriodDeligneProductSheets</code></summary>

[Lean source](../PeriodDeligneProductSheets.lean)

`SharpPeriods.DeligneProductSheets.verified` proves `Claims`. Taking the product of the finite normalizing sources of a separated curve with the base produces a simultaneous geometric presentation for arbitrary algebraic markings, also when the ambient curve is open. This result concerns the geometric comparison before any variation hypothesis.

</details>

<a name="perioddeligneconstantcurves"></a>

<details>
<summary>Moving algebraic subsets of any fixed proper curve · <code>PeriodDeligneConstantCurves</code></summary>

[Lean source](../PeriodDeligneConstantCurves.lean)

`SharpPeriods.DeligneConstantCurves.verified` proves `Claims`. For a product family with any proper complex scheme of dimension at most one, and any closed algebraic family of markings, a single finite smooth affine stratification of the base gives graded-polarizable admissible intrinsic variations in all degrees. The ambient curve may be singular, reducible or nonreduced. The proof constructs the exceptional locus, smooth source families and their maps from the normalization of the fixed curve. The strata refer to the original pair.

</details>

<a name="perioddelignefixedcurves"></a>

<details>
<summary>Admissible variations for fixed singular curves · <code>PeriodDeligneFixedCurves</code></summary>

[Lean source](../PeriodDeligneFixedCurves.lean)

`SharpPeriods.DeligneFixedCurves.verified` proves `Claims`. Let the ambient family be a product with any fixed separated finite-type complex scheme of dimension at most one. Over a finite-type affine base, every closed immersion into the product gives actual relative Betti systems with the intrinsic curve filtrations on a common finite smooth stratification. Each system has parallel integral graded polarizations, algebraic Hodge subbundles, transversality and both meromorphic-disc tests in every regular realization. The marking may vary, collide, fill components or be empty. The proof normalizes the components, adds finitely many exceptional marks, detects classes on the source curves and then descends through forgetting extra marks. It covers nonproper, reducible, singular and nonreduced fixed curves. The separate presentation theorem allows varying targets with the stated maps from fixed smooth open curves.

</details>

<a name="perioddelignecurvestratification"></a>

<details>
<summary>Every fixed separated curve over arbitrary finite-type bases · <code>PeriodDeligneCurveStratification</code></summary>

[Lean source](../PeriodDeligneCurveStratification.lean)

`SharpPeriods.DeligneCurveStratification.verified` proves `Claims`. For a product with any fixed separated finite-type complex scheme of dimension at most one and an arbitrary closed immersion marking the product, one finite smooth algebraic stratification supplies intrinsic admissible relative systems in every degree. The base may be singular or nonaffine. On each stratum the theorem uses the actual base change of the original pair. In degree one the weights run from zero to two. The result allows singularities and missing points on the underlying fixed curve. A second version permits products appearing on dense refinements of all integral affine sites, under separation and a fiber dimension bound.

</details>

<a name="perioddeligneisotrivialpairs"></a>

<details>
<summary>Admissibility for isotrivial families of singular curves · <code>PeriodDeligneIsotrivialPairs</code></summary>

[Lean source](../PeriodDeligneIsotrivialPairs.lean)

`SharpPeriods.DeligneIsotrivialPairs.verified` proves `Claims`. For a separated morphism of finite-type complex schemes, suppose jointly surjective finite-type algebraic base changes make the ambient family a product with a separated scheme of dimension at most one. The models may differ across these maps. For every closed algebraic marking, the original relative cohomology carries its intrinsic admissible graded-polarized mixed systems on one finite smooth stratification in all degrees. The proof derives the dimension bound on fibers and reduces to fixed curves via multisections. It applies to arbitrary finite étale twists. Joint surjectivity refers to scheme points, including the generic points.

</details>

<a name="perioddelignegeometriccurves"></a>

<details>
<summary>The original relative Betti flags and admissible variations · <code>PeriodDeligneGeometricCurves</code></summary>

[Lean source](../PeriodDeligneGeometricCurves.lean)

`SharpPeriods.DeligneGeometricCurves.verified` proves `Claims`. `Claims.systems` constructs a common stratification for every separated isotrivial ambient family of dimension at most one with an arbitrary closed marking. In each degree and stratum, `Certified` gives a graded-polarized system accepted in every regular realization and satisfying both boundary conditions. `Geometric` compares its weight and Hodge steps in every integer degree to those of the original scheme fibers under the actual cohomology isomorphism. `Claims.periods` gives the weight and logarithmic integration formulas for those original degree-one steps through any presentation on smooth source curves.

</details>

<a name="perioddelignevariablesources"></a>

<details>
<summary>Mixed variations for singular family quotients · <code>PeriodDeligneVariableSources</code></summary>

[Lean source](../PeriodDeligneVariableSources.lean)

`SharpPeriods.DeligneVariableSources.verified` proves `Claims`. A separated algebraic family with fibers of dimension at most one may receive finitely many proper morphisms from isotrivial curve families. Suppose points outside the original closed marking and a closed exceptional locus have unique joint preimages, and the exceptional locus adds finitely many complex points per fiber. The original pair then carries admissible graded-polarized mixed systems in every degree on a single finite smooth stratification of the base. The weight and Hodge steps are exactly the transfers of the intrinsic filtrations on the original scheme fibers. Different source components can be empty on different fibers. The proof restricts the collection to its nonempty fibers during cohomological detection. The result allows the singular identifications to vary without requiring the target to be an isotrivial ambient family.

</details>

<a name="perioddelignevaryingsingularities"></a>

<details>
<summary>Varying singular fibers over an affine base · <code>PeriodDeligneVaryingSingularities</code></summary>

[Lean source](../PeriodDeligneVaryingSingularities.lean)

`SharpPeriods.DeligneVaryingSingularities.verified` proves `Claims`. Suppose a separated family of dimension at most one is covered away from the marking and an algebraic exceptional set by a finite collection of isotrivial curve families, with proper maps, nonempty fibers and unique preimages there. Assume each fiber has only finitely many additional exceptional points. The theorem yields intrinsic admissibility for the original family on smooth strata. This allows the identifications along the exceptional set to vary.

</details>

<a name="perioddelignecurvequotients"></a>

<details>
<summary>Isotrivial source curves with varying identifications · <code>PeriodDeligneCurveQuotients</code></summary>

[Lean source](../PeriodDeligneCurveQuotients.lean)

`SharpPeriods.DeligneCurveQuotients.verified` proves `Claims`. The base may be any finite-type complex scheme. The target is a separated family with fibers of dimension at most one. A finite family of proper maps from isotrivial sources with nonempty fibers must have a unique joint preimage away from the marking and a closed exceptional locus. Finitely many extra exceptional points are allowed per fiber. Both admissibility conditions and identification of all integer Hodge and weight steps on the original pair follow on a common finite stratification. The ambient target family need not itself be isotrivial.

</details>
