# Projective quadratic curves in every genus

[`SharpPeriods.PureHyperScheme.verified`](../PeriodPureHyperScheme.lean)
constructs a smooth proper complex projective scheme for every reciprocal
branch polynomial in [PeriodPureHyperelliptic](../PeriodPureHyperelliptic/README.md).
The example `y² = x^(2g+2) + 1` has no input hypotheses on the natural number
`g`. The theorem proves strictness of the de Rham filtration and the Betti
and Hodge numbers of the actual scheme.

* [Coordinates](Coordinates.lean) uses the degree-one generators
  `t, tx, …, tx^(g+1), ty` of a standard graded algebra.
  The scheme is its projective spectrum.
* [Equations](Equations.lean) uses the homogeneous equations to prove
  that inverting `t` and `tx^(g+1)` covers the projective spectrum.
* [Ratios](Ratios.lean) and [Images](Images.lean) compute both ratio rings
  and their intersection inside the Laurent quadratic algebra.
* [Atlas](Atlas.lean) constructs the two affine open immersions, checks
  their actual restriction maps, and proves smoothness on the cover.

The empty closed subscheme provides the marked part of the pair.
The Betti numbers in degrees 0, 1 and 2 are `1, 2g, 1` and vanish above
degree 2. The first Hodge step in degree 1 has rank `g`. The theorem also
transfers the computation to schemes isomorphic to this projective model.
The scope of this entry is strictness and dimensions.
