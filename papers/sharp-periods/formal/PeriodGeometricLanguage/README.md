# The language in Theorem 1.1

[Canonical](Canonical.lean) takes a smooth, finite-type stratum
of complex dimension $d$ and the [constructed rational perverse
realization](../PeriodRelativeBettiRealization/Canonical.lean)
of an algebraic pair in degree $k+d$. Each generator is a
[single scalar graph](../PeriodGeometricScalar/Graphs.lean) in affine
coordinates. Lean proves equality of the individual graph predicates
with the expansion allowing every regular perverse realization.
This equality also holds for any selection that gives a regular
realization for each pair on these strata.

[Filtration](Filtration.lean) compares the resulting definable sets
with the languages using only affine strata, the ordinary cohomological
normalization, intrinsic algebraic sections and explicit projective
periods. Every sharp filtration on one of the equivalent expansions
works unchanged on the others.

[`verified`](Theorem.lean) includes the existence and independence
results. Its final field proves the closed [Theorem 1.1](../PeriodTheorem11.lean).
