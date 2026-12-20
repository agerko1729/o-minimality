# Duality for meromorphic connections

`SharpPeriods.BoundaryDual.verified` proves `Claims` for the dual connection \(-A^{\mathsf t}\). A full lattice pairs integrally with its dual under the ordinary row dot product.

* `Reflection` proves the Leibniz identity, reflection of the residual spectrum, and the two precise interval identities. The dual of \(V^\alpha\) is \(V^{>1-\alpha}\) of the dual connection. The dual of \(V^{>\alpha}\) is \(V^{1-\alpha}\).
* `Residue` constructs the perfect pairing of the \(\alpha\) and \(1-\alpha\) grades. It is evaluation at zero of \(t(x\cdot y)\), which is holomorphic on the indicated lattices. The normalized nilpotent operators are negative adjoints. The proof uses an arbitrary linear extension of evaluation for bilinear operations in the ambient meromorphic space. The theorem states the genuine germ evaluation formula, so the pairing is independent of that choice.
* `Annihilator` proves compatibility with arbitrary meromorphic subspaces. Their intersections with a lattice are saturated, so an integral covector there extends to one on the whole lattice. Consequently specialization of the annihilator gives precisely the annihilator of the specialized space.
* `Theorem` proves that the meromorphic dual Hodge and weight steps are bounded exhaustive flags, Griffiths transversality is preserved, and the two systems satisfy the same C1 freeness test.

This pairing uses the left V-index on the full localization. At the unipotent character the reflected grade can be zero. The normal coordinate gives the isomorphism between grades zero and one.
