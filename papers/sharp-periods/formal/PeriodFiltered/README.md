# Finite projective diagrams

The declarations are in `SharpPeriods.Filtered`. Import `PeriodFiltered`
for `verified` and its closed statement `Claims`.

* `Levels.origin` and `Blocks.origin` pass from geometric connecting
  modules of separate columns to the connecting module of a filtered
  complex. A relation on cohomology keeps track
  of representatives with zero preceding columns. If the leading
  class vanishes, subtracting a lifted coboundary advances the
  filtration. The relation is horizontal for the connecting maps.
* `Projective.origin` applies this argument to a triangular diagram
  of ordinary or logarithmic projective charts. `Components.origin`
  constructs the family and checks its incidence identities for a
  signed product of index systems. `sorted` supplies an ordering
  when the layers are given in an arbitrary order.
* `Embedded.origin` needs only chart maps preserving the projective
  coordinate ratios in the ordinary smooth case. `SmoothPair.origin`
  specializes to a single arrow. `SmoothPair.pull_eq` identifies the
  actual restriction. `coneEquiv`, `alternates` and `total` identify
  this complex with the shifted mapping cone by a degree sign.
* `sections` and `admissible` apply to independent horizontal
  sections of a projective diagram. `verified.sections` gives
  analytic-language graphs on unrestricted semialgebraic cuts.

The projective layers and their incidences are input. This development
does not resolve a singular pair or identify its cohomology with
that of a given diagram. The de Rham differential and connecting maps
are the explicit coframe operators of `PeriodCartan`.
