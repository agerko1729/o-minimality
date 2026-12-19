# Ordinary relative periods on algebraic pairs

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

## Quantifiers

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

## Geometry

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
