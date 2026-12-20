# Transport on a smooth affine hypercover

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
