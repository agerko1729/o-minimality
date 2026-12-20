# Purity from two projective-line charts

[PeriodPureSpan.lean](../PeriodPureSpan.lean) exports `SharpPeriods.PureSpan.verified`.

For a two-open Čech cover, `Absolute` means that the rings in the relative part vanish. The only remaining intersections are the first open, the second open and their overlap. The horizontal differential on the overlap is the second restriction minus the first. On a curve with no forms in degrees greater than one, surjectivity of this differential on functions and injectivity on one-forms imply all the off-diagonal vanishings. This gives strictness, odd-degree vanishing and the Hodge filtration of Tate type.

`Line` describes chart isomorphisms with two copies of the polynomial ring and a Laurent overlap, intertwining the two ordinary restrictions. The affine computations of [PeriodPureCurve](../PeriodPureCurve/README.md) verify both hypotheses for any presentation with these chart coordinates. For a geometric pair the conclusion uses the canonical form filtration and the actual Betti lattice of the given fiber. The statement in this group requires the specified coordinate isomorphisms.
