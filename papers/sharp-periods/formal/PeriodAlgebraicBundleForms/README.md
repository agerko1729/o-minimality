# Algebraic de Rham finiteness

`SharpPeriods.AlgebraicBundleForms.verified` proves the closed proposition
`SharpPeriods.AlgebraicBundleForms.Claims`. The ground field is arbitrary of
characteristic zero.

* `Alternating` splits an alternating array on a finite set of directions
  into the arrays with and without one distinguished direction.
* `Affine` computes the Kähler differential on a finite coframe of exact
  differentials. The splitting intertwines the total differential with an
  iterated sequence of cones of directional differentiation. The
  `PeriodAlgebraicBundleGrowth` and `PeriodAlgebraicBundlePush` results
  give finite-dimensional cohomology in the last, zero-dimensional base.
* `Diagram` filters the total complex of a finite diagram by node level.
  Subtracting lifted representatives and correcting by boundaries reduces
  successively to higher levels. The theorem `Diagram.finite` needs
  square-zero and exact differential coframes on each affine ring.
* The root derives finite type from the polynomial presentations of a
  `Spread.Family`. For ordinary forms, `ordinary` gives finite-dimensional
  cohomology of the canonical total complex. `reduction` supplies a finite
  basis, representatives and the reduction identities for its Gauss–Manin
  matrix.

These results do not require properness or a supplied basis. They leave the
analytic comparison and regularity of a geometric connection to separate
arguments.
