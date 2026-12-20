# Changing the affine base and the relative subset

`Marks` removes finitely many isolated points from an enlarged marking in a stable family. The geometric map is the identity on the ambient space. In degree one the integral map is invertible by `PeriodBoundaryIsolated`. The reduced fiber comparisons commute with this map, so both intrinsic filtrations survive the change.

`Theorem` constructs the reduced-fiber map under algebraic base change. It proves surjectivity on coordinate rings, identifies its action on points with Cartesian projection and checks the markings. This gives a `BoundaryRelative.Peel` and hence transfers readiness of the fiber. The proper map on total pairs gives comparison on the full Betti local systems. `rebase` recovers the realization of the original affine pair over the given test base.

`SharpPeriods.BoundaryRebase.verified : SharpPeriods.BoundaryRebase.Claims` combines both operations. It requires stability on the two pairs with the original marking and a realization on the enlarged pair. It does not prescribe flags on the fibers of the original pair.
