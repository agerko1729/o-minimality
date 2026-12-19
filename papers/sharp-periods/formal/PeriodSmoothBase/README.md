# Variation on actual complex scheme fibers

Import `PeriodSmoothBase`. The main namespace is
`SharpPeriods.Variation.Concrete`.

For a separated family of finite type over a finite-type
affine complex base, with a relatively closed subscheme,
take any affine intersection diagram and layout as in
`PeriodSchemePeriods`. No smoothness of the total
space or of the relative subscheme is required.

* `local_chart` finds coordinates inside every neighborhood
  of a smooth base point. `Neighborhood.index` is a
  homeomorphism from an open neighborhood in the actual
  base to an open set in complex coordinate space.
  `Neighborhood.regular` identifies the velocity of every
  algebraic vector field by differentiation of regular functions.
* `computes` gives the same derivative law for the integral
  of each intrinsic class in a finitely generated submodule
  stable under the connection, along any parallel Betti section.
  `computes_all` applies when cohomology is a finite module.
* For a cohomology basis, `operator` is the localized
  Gauss–Manin matrix. `connection` proves holomorphic
  flatness. `fundamental` gives a single fundamental matrix
  that recovers the values on every parallel Betti section.
* In a continuous product trivialization of the pair,
  `branch` gives the unique holomorphic solution with the
  basis values at an initial cycle. For every transported
  endpoint, the resulting functional equals the actual
  period on **every cohomology class**. `all_initial`
  works simultaneously for all initial cycles.
  `verified` combines these conclusions.

## Construction

Choose a principal open standard smooth at the base
point. A submersive algebra presentation gives an
exact Kähler basis. The algebraic derivations dual to
these differentials recover the complex derivatives.
Adjoining the parameter equations to the defining
relations gives a square system. An ambient vector
annihilating its Jacobian descends to a derivation
on the base ring annihilating the whole coframe, so
it is zero. The analytic inverse function theorem
now supplies an inverse on a small polydisc. Its
image, cut out by polynomial inequalities on the
ambient coordinates, is semialgebraic.

The periods and the Betti transport are preserved
under the canonical identification of the fibers
after localization. Every localized vector field
lifts up to an invertible denominator. Consequently
a finite stable module of original classes yields
one of pulled classes. The proof derives zero
curvature of the localized basis matrix from the
original Lie bracket identity and proves independence
of denominator choices. It does not assume that
cohomology commutes with localization or that the
pulled classes remain a basis.

## Scope

Finiteness or a finite stable submodule is an input.
The transport assertions use either a parallel Betti
section or a continuous local product of the pair.
The comparison does not assert perfectness of the
pairing or a mixed Hodge module identification.
