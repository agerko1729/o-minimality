# Relative Kähler cohomology and ordinary singular classes

Import `PeriodAlgebraicBundlePeriod`. The statements are in
`SharpPeriods.AlgebraicBundlePeriod`. The closed proposition `Claims`
and its proof `verified` collect the base change, continuity and
comparison results.

`period S E x k v b` integrates a degree-`k` relative class on a
finite diagram of affine rings against an ordinary singular Betti
class on the fiber at the complex point `x`. The construction does
not require smoothness. `Functional` shows that the absolute
integration map descends through the relative complex. The tangent
readings annihilate every base differential on each fiber.

`natural` compares the pullback of a de Rham class with the
pushforward of a cycle under a morphism of diagrams over any algebraic
map of affine bases. `value` identifies the pairing with integration
on an ordinary affine model of a fiber, and `realize` matches the
pairing used to construct the arithmetic connection. `continuity`
applies the truncated Stokes argument to the resulting cohomological
period on a lifted coordinate segment.
