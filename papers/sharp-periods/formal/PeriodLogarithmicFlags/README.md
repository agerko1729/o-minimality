# Admissibility in a logarithmic frame

[The theorem](Theorem.lean) proves the freeness of all double grades in Deligne's lattice on every meromorphic curve for two flags adapted to the same logarithmic frame in an accepted mixed system. In the Tate case with two consecutive possible Hodge indices, a rational weight system with bounded graded transport and a compatible Hodge flag suffice. The result constructs the algebraic variation and proves both boundary conditions.

[Generic](Generic.lean) identifies the actual meromorphic subspaces of sections from the specialized Betti vectors, by uniqueness on a punctured neighborhood. [Adapted](Adapted.lean) transports the two filtrations into a common basis of the normalized lattice. [Width](Width.lean) proves Griffiths transversality and supplies the relative monodromy filtration in the Tate case.
