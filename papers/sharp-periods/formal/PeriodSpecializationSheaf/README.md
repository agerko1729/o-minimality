# Rational specialization on the smooth affine site

`SharpPeriods.SpecializationSheaf.verified` applies to algebraic bundles with connection on a smooth scheme over ℂ. For every affine open and every regular function there, the canonical graph filtration on regular sections exists. It has coherent steps over the order-zero specialization operators, a rational grid and uniform nilpotence at each grade. Restriction to a smaller affine open takes the sections on either side of any jump to generators of the corresponding local sections.

- `Restriction` and `Extension` clear denominators of vector bundle sections on principal opens. On overlaps one extra power of the defining function suffices because regular sections agree whenever all their evaluations at complex points agree.
- `Finite` and `Projective` prove finite projectivity of sections on any affine open and generation after restriction.
- `Theorem` lifts the local retractions of algebraic subbundles to affine retractions, proving the saturation condition for positive division. It also combines the affine construction with the formally étale compatibility theorem.

This works on the affine site and uses the actual sheaf restrictions. The rational grid is chosen separately for each affine open and function.
