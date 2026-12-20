# Rational components of an affine fiber

`SharpPeriods.BoundaryBranches.verified : Claims` supplies the simultaneous
algebraic normalization data over an algebraically closed geometric fiber.
`Good` requires that every minimal-prime quotient have fraction field a
rational function field in one variable over the ground field, and that the
given relative ideal be nonzero on each such component. This permits
singularities, intersections, and arbitrary nilpotent structure on the
original fiber.

* Minimal-prime incomparability yields a function on the reduced
  fiber supported on a single component. The conductors from
  [BoundaryParameter](../PeriodBoundaryParameter/README.md) are
  multiplied by these functions. Auxiliary marks contain the
  resulting zeros and the inverse image of the relative marking.
* The intersection of the kernels is nil by the minimal-prime
  decomposition of the nilradical. Coefficient tests in a field
  supply the remaining simultaneous data of
  [BoundaryAtlas](../PeriodBoundaryAtlas/README.md).
* A semilinear isomorphism matches the minimal primes, their
  function fields, and the closed relative subsets.
  [BoundaryLefschetz](../PeriodBoundaryLefschetz/README.md) thus
  transfers tests on all complex fibers to an arbitrary geometric
  generic fiber of the indicated cardinality.

This result constructs the generic algebraic data. A separate
spreading argument is needed for moving families.
