# The geometric component test with isolated points

`SharpPeriods.BoundaryPointBranches.verified : SharpPeriods.BoundaryPointBranches.Claims` allows a surviving component to be a point or have rational function field in one variable. On a finite-type affine complex scheme this is tested by maximality of the minimal prime or an isomorphism of its fraction field with `RatFunc ℂ`.

The transfer theorem tests complex fibers over the image of a specified affine base map. In the geometric extension it enlarges the marking by the closed subset defined by the intersection of minimal primes admitting a compatible embedding of their quotient into the extension field. Every point component is included. Each remaining geometric component has a rational function field in one variable. See [the component test](../PeriodBoundaryBranches/README.md).

This is an algebraic construction. Flatness ensures that the corresponding generic primes contract to minimal primes. The specialization of the added locus to isolated point sets requires a separate argument.
