# Geometric periods and parameter integrals

The closed certificate is `SharpPeriods.GeometricIntegrals.verified`.

* `decompose` partitions the affine open supporting an algebraic section. Over each piece, the graph of its single-valued scalar period is exactly the projected graph of a finite diagram of completed algebraic forms with an ordinary Betti pairing.
* `compare` transfers the section to a relative de Rham class and realizes all its periods in one diagram on the model chart. `computes` identifies the two integrals on tame chains, and `representative` supplies such chains for all total homology classes.
* `minimal` proves that an expansion admits geometric scalar periods if and only if it admits the convergence loci and values of absolutely convergent semialgebraic parameter integrals. `intrinsic` and `projective` give equality of definable sets with the intrinsic scheme and projective period languages.

The size of an individual diagram is finite. The decomposition gives no numerical bound in terms of the input family for a general regular realization. The explicit bounds in Theorem 1.1 are for the specified presentations and integrals.
