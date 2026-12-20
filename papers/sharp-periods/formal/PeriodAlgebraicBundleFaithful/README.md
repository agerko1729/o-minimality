# The full comparison over a smooth coordinate chart

`SharpPeriods.AlgebraicBundleFaithful.verified` proves `Claims`.
For a relatively smooth diagram with a regular comparison model
in degree `k`, it gives the unique base-linear isomorphism from
relative Kähler de Rham cohomology to the sections of the model
defined by integration, including its differential equation.
`LocalModels` asks only for the existence of comparison models
in degrees below `k` near each maximal ideal of the base.
They may have different frames and need not be compatible.

* `Face.good` cuts by any function with one invertible partial derivative.
  It constructs a coframe on the cut and proves that the defining
  equation is a non-zero-divisor.
* `Chase.zero` and `no_torsion` show that surjectivity of specialization
  in the preceding degree kills torsion in the current degree.
* `ann_dense` uses generic freeness on every component. `faithful` chooses
  a maximal annihilator among nonzero classes with zero periods.
  It is prime. If powers of the derivatives of annihilating functions
  also annihilate the classes, this prime is a differential ideal,
  contrary to differential simplicity.
* `valid` proves that power condition by inverting each partial
  derivative and cutting. The induction hypothesis makes the comparison
  faithful on the cut in the preceding degree, so the surjectivity
  theorem of `PeriodAlgebraicBundleCoherent` lifts the classes there.
  `comparison` passes from simultaneous models to local models.
