# Moving curves with several rational components

`SharpPeriods.BoundaryComponents.verified : SharpPeriods.BoundaryComponents.Claims` covers families obtained from finitely many disjoint moving punctured lines. On each line there are finitely many distinct moving auxiliary sections, at least one. A proper map of total spaces is onto in each fiber. Identifications may occur between points of one component or of different components. The collision pattern and the choice of surviving relative marks are locally constant. An empty final marking is allowed.

* `Source` constructs continuous component inclusions and retractions respecting the auxiliary marks.
* `Products` moves all the marks and poles simultaneously and descends the product through the quotient. It proves local products and stability for the singular family.
* `Excision` enlarges the marking to include the images of all auxiliary points. Normalization induces an isomorphism on integral relative homology of the enlarged pair in every degree. Products and the isomorphism yield maps of the actual path transports.
* `Theorem` computes the surjective sum of the component maps on degree-one cohomology. Every relation restricts to zero on all absolute loops of each component. For moving algebraic lines over a smooth affine base, [BoundarySum](../PeriodBoundarySum/README.md) constructs rational graded-polarizable mixed flags and proves both disc conditions in every regular perverse realization.

The positive construction uses the moving normalizations and their maps. No trivialization, filtration or monodromy data are assumed. Compatibility with changes of the component labels requires a separate comparison.
