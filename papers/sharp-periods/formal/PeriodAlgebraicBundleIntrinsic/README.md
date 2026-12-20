# Integration on the intrinsic sheaf

`SharpPeriods.AlgebraicBundleIntrinsic.verified` proves `Claims`.
For a homologically stable family over a smooth complex scheme, assume
the total family is separated over the base and both it and its
closed marking are smooth over the base. Integration then gives a
unique isomorphism from the sheaf of local completed de Rham
classes to the underlying sheaf of sections of **any** regular
singular algebraic realization of the relative Betti cohomology.
`canonical` applies to the constructed realization for any choice of
shift. The isomorphism holds over the whole base.

* `equal` compares two local classes on smaller common affine covers
  through every scheme point. Equality of all periods there gives
  equality of the cohomology classes by
  `AlgebraicBundleSmooth.faithful`.
* `near` realizes an arbitrary bundle section by a class near each
  scheme point. `surjective` glues these classes by `equal`.
* `bijective` and `comparison` identify the regular sections on
  every Zariski open. The sheaf isomorphism is stated for the
  underlying sheaves of sets. The chart comparison in
  `AlgebraicBundleSmooth.sections` is linear over the coordinate
  ring.

For a family with singular terms the forward comparison, uniqueness
of each bundle section, and compatibility with transport are available
in `PeriodAlgebraicBundleClasses`.
