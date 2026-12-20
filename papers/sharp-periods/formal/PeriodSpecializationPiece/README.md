# Specialized tangential differential modules

`SharpPeriods.SpecializationPiece.verified` treats the actual rational grades of the intrinsic graph filtration over smooth affine complex algebras. The grade is the image of the step Vᵅ modulo the union of the higher steps. It is supported on the zero locus of the regular function.

- `Arrow` constructs the tangential flat connection on the graph and functorial maps on its grades.
- `Variation` descends the connection, gives a horizontal nilpotent N = ∂ₜt − α on each grade, and proves the two composition laws for t and ∂ₜ. At α = 0 both compositions give N on their respective grades. Away from this jump both arrows are isomorphisms.
- `Generation` proves finite differential generation of the grade using the nilpotence exponent and generators of a graph step.
- `Theorem` proves naturality and gives the induced horizontal comparison on the grades.

These algebraic statements do not identify the grades with the topological nearby- or vanishing-cycle functors.
