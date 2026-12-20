# Descent for open curves

`SharpPeriods.PureGraphDescent.verified` works with stable Betti pairs over smooth bases. `Models` chooses a smooth projective compactification of each open curve and records finiteness of its relative marks. The resulting Hodge and weight flags are independent of these choices. `compatible` compares them under the actual canonical isomorphism on Betti cohomology after base change.

`Good P i l` asserts existence of these models and admissibility in the indicated weight interval. A proper étale surjection with stable pullback descends this conclusion by trace. The proof constructs the downstairs compactifications by composing with inverse scheme isomorphisms of fibers. In the absolute case `Absolute.all` gives ordinary graded polarizations and the two boundary tests for every weight interval containing the variation. `ordered` and `product` treat an ordered graph complement presented with any boundary having no complex points.
