# Tubes over complex local coordinates

`Tube.construct` gives an open tube over the zero fiber of the first coordinate of any local homeomorphism from a metric space to a product of the complex line with a topological space. Each normal disc has a positive radius depending continuously on the point of the fiber. The tube map preserves the remaining coordinates.

* `Sheet` constructs local inverse sheets. Agreement on connected radial discs gives both compatibility and injectivity.
* `Neighborhood` glues the sheets and chooses a continuous minorant for the available radii. Rescaling identifies the tube with the unit disc times the fiber.
* `Contraction` gives the homotopy equivalence by projection to the fiber, on the tube and on radial sectors with a star-convex cross section.
* `Theorem` supplies the two slits covering the punctured tube and the disjoint upper and lower half-discs covering their overlap.

The chosen radius need only be continuous. The topological result imposes no properness requirement on the local homeomorphism. `Tube.verified` gathers the conclusions.
