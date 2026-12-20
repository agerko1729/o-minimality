# Geometric generic rational components

`SharpPeriods.BoundaryRationalOpen.verified : SharpPeriods.BoundaryRationalOpen.Claims` proves that having rational curve or point components outside the marking on the geometric generic fiber is equivalent to the same property on all complex fibers over some nonempty principal open.

`normalized` uses the finite collection of specialized birational maps and their kernels to identify the minimal primes. `descends` passes through a quotient that covers all points off the marking. `Fits.restore` restores points added to the marking. If only finitely many points of a prime component meet the complement, the Nullstellensatz makes this component a point. The reverse implication preserves the marking by semilinear specialization in the prescribed open.

Fully marked components need not satisfy the rationality condition. This result does not require an upper bound on their dimension.
