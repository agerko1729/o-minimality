# Identification with Deligne's mixed structures on affine curves

`Line` constructs a smooth projective compactification for each punctured line and compares its marked relative cohomology via the actual homeomorphism to the affine scheme. The periods of regular units span the explicit first Hodge step. The endpoint classes vanish under restriction to absolute cohomology. These inclusions prove that the inverse Betti comparison is a morphism of mixed structures. Strictness gives both inclusions in the forward direction and equality for every step, for every compactification.

`Theorem` proves that the independently constructed `DeligneCurves.mixed` on any affine algebraic curve satisfies the functoriality tests of `BoundaryDeligne`. It follows that whenever the elementary intrinsic structure exists it agrees exactly with this compactification and modification construction. The proof applies to arbitrary algebraic markings. The last dimension lemma proves that a union of irreducible components that are points or rational curves has scheme dimension at most one.

`SharpPeriods.BoundaryCurveHodge.verified : SharpPeriods.BoundaryCurveHodge.Claims` records the compactification, functoriality, rational case and dimension bound. The comparison in degree one is equality of the entire rational mixed structure. It concerns the curve construction in `PeriodDeligneCurves`.
