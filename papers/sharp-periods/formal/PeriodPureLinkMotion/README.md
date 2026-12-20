# Transport of the relative cup pairing

`SharpPeriods.PureLinkMotion.verified` gives a topological criterion for transporting the pairing with the open complement through a cylinder.

* `Primitives` normalizes local singular primitives at points of the marking. If the marking and the ambient space have local path bases there, the normalized functions vanish on the marking and agree as germs on overlaps. Regularity and compactness of the marking allow a single function to realize these germs. Subtracting its coboundary gives a supported representative.
* `Potentials.pull` verifies the local primitive condition when first cohomology comes by pullback from a space with local primitives. A complex curve has this property.
* `transport` compares two inclusions into the cylinder, each with a commuting inclusion of the open complements. If every relative and open class at the first end lifts to the cylinder, and all three Betti transport maps respect those lifts, the cup product commutes with transport.

The cylinder, its support property, and the three transport maps are explicit inputs to the last theorem.
