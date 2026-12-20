# Canonical lattice and the two boundary conditions for a logarithmic frame

[Theorem.lean](Theorem.lean) assembles `SharpPeriods.MarkedLattice.verified`. [Strict.lean](Strict.lean) gives a general sufficient condition for freeness of the two successive graded quotients. A logarithmic basis with nilpotent residue must be adapted to both flags. Its coordinate projections are only required to preserve the lattice and Hodge steps. They need not be horizontal.

[Geometric.lean](Geometric.lean) computes the actual Gauss–Manin matrix of the two-node algebraic de Rham complex of a punctured line relative to ordered marks. On every meromorphic field point it has just one possibly nonzero block of Euler logarithmic derivatives of units. [Euler.lean](Euler.lean) proves that the original lattice is the unique lattice with nilpotent residue, that the double graded quotients are free there and that every holomorphic change of disc parameter passes the same test.

[Comparison.lean](Comparison.lean) identifies the weight and Hodge steps in singular cohomology. The log of the positive turn is minus \(2\pi i\) times the residue acting on rows. The relative monodromy filtration exists even without a horizontal splitting.
