# Homological degrees in the axial limit

`SharpPeriods.AlgebraicBundleAxial.verified` proves `Claims`.
In extending a generically regular degree-`k` period to a
whole chart, it suffices to know surjectivity in degree `k+1`
for first-fiber inclusions over paths. The transport for
degree `k` is included in `Behaves`.

`primitive` projects a truncated Stokes cocycle to one degree
before testing its cohomology class. `continuous` uses such
primitives and finitely supported evaluations. `continuity`
transfers that limit to graded relative Kähler cohomology.
This refinement permits the use of truncated algebraic hypercovers.
