# The disc tests on a specified logarithmic compactification

`SharpPeriods.BoundaryOverlap.verified : SharpPeriods.BoundaryOverlap.Claims` is the closed target.
It concerns the two separate tests for the given smooth mixed realization and the conjunction `BoundaryMixed.Both`.
For a compactification with logarithmic frames as below, the tests are equivalent to the following conditions on the charts.

* At every complex point, each sum of a Hodge step and a weight step has the rank it has at the generic point.
* For each vector of contact orders at that point, the corresponding sum of residues has a unique relative monodromy filtration for the given weights.

The orders are positive integers on exactly the components through the point and zero otherwise.
The second condition quantifies over all such vectors.
The comparison uses the actual transported cohomology and the specified Hodge and weight flags.

## Presentation and hypotheses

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

## Proof

`Equations` evaluates the algebraic frame identities along arbitrary meromorphic field points.
`Lifts` compares points of different affine charts on a common neighborhood. Finite type implies simultaneous eventual equality of their meromorphic representatives. It applies the valuative criterion to the local ring of convergent germs, then factors the resulting map through the open chart of its center.
`Theorem` proves both directions, using invariance under ramification and the prescribed-contact arcs of `PeriodBoundaryCrossings`.
The conclusion is a criterion for [Saito's disc tests](https://arxiv.org/pdf/1307.2140), Remark 3.2. It makes no existence or automatic-admissibility claim for arbitrary mixed flags.
