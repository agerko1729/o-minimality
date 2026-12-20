# A geometric graded-polarizable mixed Tate system

The grouped target is [`SharpPeriods.MarkedVariation.verified`](Theorem.lean). The base is a smooth complex affine scheme, the fibers are punctured affine lines relative to a nonempty finite set of marks, and the labeled sections have invertible pairwise differences.

[Intrinsic.lean](Intrinsic.lean) and [Integration.lean](Integration.lean) put the fiberwise Deligne filtrations on the actual Betti sheaf. The weight-zero part annihilates all absolute loops. The first Hodge step is spanned by logarithms of regular units. The frame agrees with integration of the full algebraic two-node de Rham complex. [System.lean](System.lean) constructs the parallel rational graded polarizations. [Arithmetic.lean](Arithmetic.lean) identifies exactly when the Hodge step is rational. All the ratios of marked differences must be roots of unity.

The filtrations have intrinsic descriptions. The polarizations on their grades involve a choice. The constructions here apply in relative degree one.
