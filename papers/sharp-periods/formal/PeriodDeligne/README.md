# The linear algebra of one step of Deligne's weight filtration

`SharpPeriods.Deligne.verified` proves the closed proposition `Claims`.

* `Filtration` defines decreasing filtrations of graded complexes and their images in cohomology. The criterion `Filtration.mem` uses homogeneous cocycles.
* `Flags` keeps the two Hodge flags separate. `Mixed W b l` says the induced flags on each quotient W(i+1)/W(i) are opposed in weight b+i. The proof of `top_weight` uses strictness to show that the image of a pure source of the top weight meets no earlier weight.
* `Splice` treats five terms of an exact sequence. The two connecting maps preserve the flags. The two middle maps are strict. Opposition on the preceding weight filtration and purity of the two new source terms imply opposition on the extended filtration. In particular the lower weights pull back with their original flags despite the possible kernel of the inclusion on cohomology.
* `Real` treats conjugate flags, transfer by a linear isomorphism, and the comparison of mixed filtrations under a map that preserves them in one direction.

The weight parameter b is an integer. The statements concern complex vector spaces and include a construction with conjugation from a full Betti lattice. A geometric application must still produce the pure pieces, the real structure, and the filtered exact sequence.
