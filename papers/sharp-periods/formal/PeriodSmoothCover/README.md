# Smooth affine sources for singular schemes

[Theorem.lean](Theorem.lean) exports `SharpPeriods.SmoothCover.verified`.
For every finite-type complex scheme X, there is a smooth affine scheme
Y with a morphism to X having the following property on complex points.
Every convergent sequence has a subsequence with convergent lifts, and
the limit maps to the prescribed limit. The proof works for nonreduced
and nonseparated targets as well. It does not assert properness or
birationality.

* [Separated.lean](Separated.lean) uses jets and Krull intersection
  to pass from vanishing on an analytic neighborhood in étale
  coordinates to an algebraic annihilator nonzero at the center.
* [Face.lean](Face.lean) and [Factor.lean](Factor.lean) treat coordinate
  faces of the charts that monomialize the product of the defining
  equations. After extraction the support of the coordinates is fixed.
* [Charts.lean](Charts.lean) and [Affine.lean](Affine.lean) construct
  finitely many principal opens mapping to the given quotient ring.
* [Source.lean](Source.lean) takes the finite disjoint union.
  [Theorem.lean](Theorem.lean) applies the affine result on open charts
  of X. The [hypercover construction](../PeriodHypercover/README.md)
  applies this result to matching schemes.
