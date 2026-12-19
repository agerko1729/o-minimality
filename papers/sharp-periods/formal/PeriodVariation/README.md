# Periods and the intrinsic Gauss–Manin connection

Import `PeriodVariation`. The main namespace is
`SharpPeriods.Variation`.

* `horizontal` proves the holomorphic linear system for the
  actual integrals of a finite system of intrinsic classes and
  any parallel Betti class. The entries of the system come
  from `FormalConnection.gauss` on relative cohomology.
  The classes need not be independent.
* `finite_horizontal` differentiates an individual period
  by applying the connection to its cohomology class.
  The class must be in a finitely generated stable submodule.
  `differentiates` applies to every class when the module
  is finite.
* `initial` identifies the integral at arbitrary transported
  classes with the solution arising from one initial class
  under a continuous product trivialization.
* `transport_matrix` constructs a single fundamental
  matrix for a cohomology basis. It transports the vectors
  of actual period values for all initial Betti classes
  and all paths in the trivialization. `verified` combines
  this result and covariant differentiation.

## How the comparison works

The ordered coordinates on the base have a dual family of
derivations and their differentials span the module of
Kähler differentials. The analytic chart is open and stable
under contraction in each coordinate. Its image on the
base is semialgebraic.

Take simultaneous absolute lifts of the intrinsic classes.
Adjoin scalar weight variables to the entire diagram. On
the preimage of a coordinate slice evaluate those variables
by a holomorphic solution of the adjoint equation. The
absolute coboundary vanishes on every smooth test germ
there. Stokes gives one ordinary pairing on the whole
preimage, whose restriction at either endpoint is the
weighted sum of the relative periods. Transported Betti
classes have the same image in this preimage.

Conservation against every adjoint solution along each
coordinate gives a differential equation and analyticity
by successive one-variable fundamental matrices. This
argument uses no smoothness of the cycles, the paths or
the initial function of period values. For a basis,
algebraic flatness also yields zero curvature of the matrix
and a single holomorphic fundamental matrix on the chart.

These results do not assert that every relative
cohomology module is finite, or that integration is an
isomorphism onto the dual of Betti homology.
