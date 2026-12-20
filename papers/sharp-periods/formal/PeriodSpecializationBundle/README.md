# Specialization of a scheme connection

The entry point is `SharpPeriods.SpecializationBundle.verified : Claims`.
The input is a smooth complex scheme with a locally free sheaf of finite type
and an algebraic connection, as in
[PeriodAlgebraicBundle](../PeriodAlgebraicBundle/README.md).

* `moduleAt` takes the actual affine sections and covariant derivatives.
* `Locally` requires membership in a class with the
  [affine operations](../PeriodSpecializationModules/README.md)
  and [curve extension property](../PeriodSpecializationBoundary/README.md)
  on a covering by framed charts.
* `Covered` allows the class to vary with the chart and requires only the
  finite sequence of operations used by that chart.
* `Covered.rational` chooses a chart containing the scheme point
  of the generic curve map. This gives rational regularity of the
  intrinsic Euler action at every place of the curve, including
  places where the map does not extend to the original scheme.
* `Covered.frames`, `Covered.assemble` and `Covered.graph`
  apply the scheme continuation results to relations or single-valued
  graphs on finite semialgebraic pieces.

The hypothesis on the period relation is the horizontal branch
condition of `AlgebraicBundle.Locus`. The specialization argument
establishes the required regularity and rational exponents. Recognition
of a geometric period pairing as such a branch is a separate question.
