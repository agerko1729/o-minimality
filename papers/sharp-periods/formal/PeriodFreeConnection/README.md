# Realizing a flat module on an affine scheme

[Theorem.lean](Theorem.lean) exports `SharpPeriods.FreeConnection.verified`.
The inputs are algebraic differential coordinates, a finite free
module, and a Leibniz action of algebraic vector fields with zero
curvature.

* [Flat.lean](Flat.lean) and [Restriction.lean](Restriction.lean)
  extend the operator by the chain rule and prove flatness and
  compatibility with changes of rings and frames.
* [Model.lean](Model.lean) constructs the connection on the actual
  free sheaf of the affine scheme. [Dual.lean](Dual.lean) identifies
  its complex covectors and the evaluation of sections.
* [Compare.lean](Compare.lean) recovers the isomorphism on flat
  cohomology germs from the differential equations for a locally
  transported basis of periods. See also the comparison of the
  [shifted relative direct image](../PeriodGeometricPeriods/Model.lean).
* [Arithmetic.lean](Arithmetic.lean) transports global nilpotence
  from the module over its fraction fields to the connection in
  every smooth scheme chart.
