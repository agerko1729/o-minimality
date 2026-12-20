# Admissibility from compatible Betti systems

`SharpPeriods.BoundaryRestriction.verified : SharpPeriods.BoundaryRestriction.Claims` treats accepted mixed systems with different weight lists and choices of regular realization. The two filtrations must correspond at every integer on the compared fibers. The flat comparison must respect the rational structures. Admissibility pulls back for any scheme map and is equivalent when the map is locally of finite type and its image contains a dense open.

`Links` can construct the comparison without a stable system on a common ambient base. `Link` identifies the actual cycles, path transport in both directions and the integral cohomology lattice with those of another family over complex points of that base. `chart` gives the link for a stable pullback of an ordinary pair. Compatible maps to the ambient base give an integral comparison between the two stable systems.

`Theorem` also allows a collection of sources covering a dense open. `Link.covers` verifies compatibility using common fields of weight and Hodge subspaces on the original fibers. The proof transfers the mixed system to the source using `PeriodBoundaryMaps`, applies `PeriodBoundaryIndex` and invokes the dense-open disc criterion.
