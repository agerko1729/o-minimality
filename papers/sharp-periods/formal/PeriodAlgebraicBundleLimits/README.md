# Limits of transported fiber integrals

Import `PeriodAlgebraicBundleLimits`. The statements are in
`SharpPeriods.AlgebraicBundleLimits`. The closed proposition `Claims`
and proof `verified` give the continuity criterion `continuity`.

A path with a continuous time coordinate can be split at any time into
two consecutive segments. The hypotheses require that tame cochains
compute ordinary cohomology on each segment, that the initial fiber
surjects onto the homology over the full path, and that the cycle
follows parallel transport. They also ask for truncations of the
differential of an inhomogeneous cochain. These cocycles equal the
differential on the first segment, vanish on the second segment and
on the initial fiber, and converge to zero on each simplex as the
splitting point tends to zero.

`Tests` develops duality for functionals which read finitely many
coordinates of a product. Each Betti class can be tested this way
even after passing from ordinary to tame cochains. `Restrictions`
shows that the difference of two fiber evaluations across a path is
one fixed finite functional of the differential. The initial fiber
detects all degrees of the path cohomology. Consequently each
truncation has a primitive. Splitting the path shows that the
difference of the evaluations on the first segment equals the fixed
finite functional of the truncation on the full path. Pointwise
convergence therefore suffices for the limit at the initial fiber.
