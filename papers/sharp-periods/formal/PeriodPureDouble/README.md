# Differentials on a quadratic curve

[`SharpPeriods.PureDouble.verified`](../PeriodPureDouble.lean) treats a ring
of the form `R[y]/(y² − f)`, implemented as `QuadraticAlgebra R f 0`.
Start with a Kähler generator on `R`, with dual derivation `D`, and
Bézout coefficients for `f` and `D(f)/2`.

* [Algebra](Algebra.lean) gives the universal evaluation map and the two
  coordinates of a change of variables.
* [Derivation](Derivation.lean) extends `yD` to the cover by sending
  `y` to `D(f)/2`.
* [Generator](Generator.lean) constructs a global Kähler generator whose
  product with `y` is the pullback of the base generator. Its expression
  using the Bézout coefficients is regular through the branch points.
* [Transition](Transition.lean) proves the chain rule and the transition
  law for all one-forms.
* [Smooth](Smooth.lean) corrects arbitrary lifts across square-zero ideals.
  This proves smoothness of the cover over the complex numbers whenever
  the base ring is smooth.

This group concerns the affine ring and its actual Kähler module.
It makes no properness or cohomology assumption.
