# Real structures on the geometric fiber

[`SharpPeriods.PureTransfer.verified`](../PeriodPureTransfer.lean)
proves that the comparison from the smooth fiber over the complex point
to the actual singular cohomology of the family at that point identifies
the integral lattices in both directions.

[Polarization](Polarization.lean) transports every summand and the bilinear
form across a complex isomorphism carrying one lattice onto the other.
Lattice conjugation commutes with this isomorphism. The theorem on
the period side uses the canonical comparison of the two singular pairs.

Consequently opposition on the scheme fiber gives opposition with
`MixedStrictness.starV` on the family cohomology. Strictness and integral
polarizability on the scheme fiber give the full geometric pure conclusion.
