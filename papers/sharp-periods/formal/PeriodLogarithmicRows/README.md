# Algebraicity and the canonical extension of logarithmic period frames

[The checked result](Theorem.lean) applies to any smooth stable algebraic pair with a [Betti basis](Frame.lean) obeying the logarithmic transport law of regular units. It applies independently to every regular realization. The basis comes from global algebraic sections, and every subset spans an algebraic subbundle.

On an arbitrary meromorphic arc the actual basis rows span the normalized Deligne lattice, with nilpotent residue and no ramification. On the covering half-plane the period matrix factors into a triangular matrix of logarithms times a constant invertible matrix. Removing the monodromy leaves a holomorphic invertible factor at zero. The [germ comparison](Germ.lean) and [lattice theorem](Existence.lean) work in an arbitrary algebraic chart. The transport law is a hypothesis here. It is verified for the scheme of a moving marked punctured line.
