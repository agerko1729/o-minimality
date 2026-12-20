# Integral relative cup product

`SharpPeriods.PureLinkIntegral.verified` proves that pairing integral relative and open classes gives an integral two-class of the compact curve.

* `Subdivision` checks integrality of the mesh of a simplex by its recursive coning and face formula. Iterating the subdivision of any integral chain preserves the integrality of its evaluations against an integer-valued cochain.
* `lattice_of_local` applies this in arbitrary positive degree. A closed cochain locally agreeing with a possibly nonclosed integer-valued cochain belongs to the Betti lattice.
* `pairs` applies the criterion to the Alexander–Whitney product. The relative cochain can be chosen integer-valued and zero near the finite marking. The open cochain can be extended by zero on simplices leaving the complement.

The result gives integrality of the pairing. It does not assert that its determinant in lattice bases is a unit.
