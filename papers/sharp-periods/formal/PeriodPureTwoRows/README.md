# Curve cohomology from affine coordinates

[`SharpPeriods.PureTwoRows.verified`](../PeriodPureTwoRows.lean) computes the Betti
numbers of the actual complex projective line. In degrees 0 and 2 they are 1.
They are zero in all other degrees. The cohomology here is the dual of singular
homology of the fiber over the identity point of the complex base.

* [Pair](Pair.lean) identifies the absolute two-chart Čech differential.
* [Model](Model.lean) and [Coordinates](Coordinates.lean) identify horizontal
  cohomology with the kernel and cokernel of a linear coordinate presentation,
  including formulas on cycles.
* [Counts](Counts.lean) and [Dimensions](Dimensions.lean) convert the four
  entries of a curve Hodge table and strictness into dimensions of de Rham
  cohomology and its filtration.
* [Line](Line.lean) computes those entries by the Laurent twists 0 and −2.
  The projective-line specialization uses the smooth scheme, cover,
  and strictness proved in [PeriodPureProj](../PeriodPureProj/README.md).

The general dimension formula uses a specified table and strictness.
Perfect integration carries the counts and the degree-two filtration to
the intrinsic Betti space.
