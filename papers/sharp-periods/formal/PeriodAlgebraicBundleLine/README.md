# Algebraic base change along a line

The closed statement is `SharpPeriods.AlgebraicBundleLine.Claims`, proved by `verified`.

A sheet consists of polynomial equations on finitely many generators of an affine algebra and coordinate polynomials that complete the equations to a square Jacobian with invertible determinant. There is a commuting dual derivation frame. A solution of the equations gives an actual rational point of the algebra. `Sheet.ofSmooth` constructs these data from an ordinary smooth presentation. `Sheet.fiber` and `Sheet.away` preserve the structure under slicing by a coordinate and localization at an arbitrary element. `nonzerodiv` proves that a coordinate minus a scalar is regular, by stabilizing the annihilators of its powers and differentiating.

For a chosen coordinate, `Forms.vertical` is the ordinary relative de Rham complex with all exterior degrees together. Its Weyl operators are multiplication by the coordinate and coefficientwise differentiation in its dual direction. `Forms.split_bijective` identifies absolute cohomology with the cohomology of the cone of this derivative. `Sheet.projection` transfers holonomicity and the integral polynomial criterion through all the other directions.

`Line.exists_frame` gives free polynomial generators off one nonzero polynomial. `Sheet.exact` identifies the quotient complex by a translated coordinate with the complex of the actual fiber. The coordinate stays injective on cohomology at any scalar where the exceptional polynomial is nonzero. `Sheet.basis_apply` identifies the resulting fiber basis as the restrictions of fixed relative classes. No smoothness or freeness of relative cohomology is assumed.

`rays` independently constructs two open contractible cuts of any finitely punctured complex plane. Their intersection has one more contractible strip than there are punctures. `Cut.separate` places a puncture strictly between the rotated real coordinates of each pair of samples.

These results are algebraic base change and a topological construction for comparison. This module does not identify algebraic classes with Betti cohomology.
