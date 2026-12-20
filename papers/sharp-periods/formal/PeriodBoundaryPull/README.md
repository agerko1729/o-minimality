# Freeness on ramified discs

`SharpPeriods.BoundaryPull.verified : Claims` connects
[Deligne lattices](../PeriodBoundaryLattice/README.md) and the
[double quotient test](../PeriodBoundaryFlag/README.md).
For increasing \(W\) and decreasing \(F\) on a meromorphic vector
space, `Strict P F W` takes the intersections of the two filtrations
with the actual holomorphic lattice \(P\) and requires freeness of
every \(\operatorname{Gr}^p_F\operatorname{Gr}^W_i P\).

[Parameter](Parameter.lean) constructs maps on convergent
holomorphic and meromorphic germs for every nonconstant holomorphic
substitution \(z\mapsto p(z)\) through zero. It computes the pullback
matrix of the connection, including the factor \(zp'/p\). This
factor is regular and its value at zero is the multiplicity of \(p\).

[Comparison](Comparison.lean) compares `Strict` with the basis test,
shows invariance under horizontal changes of presentation, and
identifies the existence of a nilpotent-residue lattice on a power
cover with unipotence of the corresponding power of the actual deck
transformation.

[Theorem](Theorem.lean) defines `Covered` by testing `Strict` on a
power cover with nilpotent residue. Given rational regularity,
such covers exist, all give the same answer, and the answer survives
any nonconstant holomorphic substitution through zero. To compare
the two orders of a power cover and a substitution, the proof takes
a local holomorphic root of the unit in \(p(z)=z^m u(z)\).
Single weights, nested steps and mixed filtrations split by
horizontal Hodge-preserving projections pass the test.

A pullback without re-normalization preserves the nilpotent
lattice. For general rational exponents `Change.normalized` checks
that the newly scaled exponents still lie in the desired set.
The results distinguish a test on a specific original lattice from
the test on unipotent covers.
