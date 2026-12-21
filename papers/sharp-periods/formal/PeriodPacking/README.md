# Selecting period charts at a common scale

Import `PeriodPacking` for the closed specification
`SharpPeriods.Packing.verified : Claims`.

- `Raw` fixes the polynomial equations and rational projection of each
  label. The local logarithmic model can vary over that label. The
  estimates use individual coefficients, point evaluations and
  reciprocal bounds on the lifted closed polydisc of radius 16.
- `Compact` proves that a compact lifting set covered by local windows
  admits a common bound on all these data and a common neighborhood
  radius. The auxiliary predicate on a window is preserved.
- `Projective` applies compactness to the projective alteration of an
  arbitrary nonzero complex polynomial. The local model hypothesis
  specifies ball domains, dominance on every neighborhood, a width
  bound and degree bounds. The conclusion covers the whole ordinary
  base, including unbounded regions.
- `Profile` bounds the selector and logarithmic presentation on each
  disc. `Table` uses a finite mesh in each bounded source and packs
  the selected windows into a family of compact parts. Both the local
  profile and the bound for the family are monotone and primitive
  recursive in the supplied integer scale.

Compactness gives existence of a common scale. For the weighted
volume systems, the [logarithmic models](../PeriodGauges/README.md)
and [`Witness.scale_verified`](../PeriodWitness/Theorem.lean)
supply the numerical bound needed by `family`.
