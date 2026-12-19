# Periods on diagrams of affine complex points

Import `PeriodAffineRings`. The namespace is
`SharpPeriods.AffineRings`.

* `affine` chooses generators of any finite-type complex algebra.
  `Affine.locus_iff` and `Affine.fiber_iff` identify the coordinate
  loci with actual complex points annihilating an ideal, optionally
  over a prescribed point of the base.
* `layout` makes these choices for all rings in a finite diagram.
  `Layout.geometry` and `Layout.realize` construct the semialgebraic
  diagram and the evaluations needed by `PeriodHartshorne`.
* `Layout.pairing`, `Layout.evaluates` and `Layout.unique`
  characterize the pairing by integration of every finite
  representative of the completed class.
* `Layout.definable` gives definability for scalar continuation
  in the semialgebraic integral reduct. `Layout.uniform` bounds
  all such graphs with the same algebraic class by
  `Counts.upper 582 (max N d)`. The constant `d` depends on
  the algebraic data and the class. The cut domain and initial
  Betti class may vary.
* `consequences` works in caller-chosen coordinates.
  `verified` gives the result directly from finite generation.

The weights are constants from the complex numbers. Weighted
two-step pullbacks cancel on the coordinate algebras.
`Layout.pull_cancel` proves cancellation of the topological
diagram after every pullback, including along paths.
The Noetherian property supplies finite equations for the
ideals. Polynomial representatives give smooth ambient
extensions, even for nonreduced ideals and singular fibers.

The cohomology used here is the completed total de Rham
complex of the given rings and ideals. There is no assertion
that an arbitrary diagram computes a specified global pair.
