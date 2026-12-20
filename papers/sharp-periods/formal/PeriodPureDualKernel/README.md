# Algebraicity of the dual Hodge filtration

The first Hodge step on the open companion is the common kernel of equations obtained by pairing against the marked Hodge basis. `SharpPeriods.PureDualKernel.verified` proves that this kernel is an algebraic subbundle in every regular realization of the open family.

`Matrix` lifts a vector in the fiber kernel to a section in the kernel over the coordinate ring. The construction corrects a constant lift using Cramer's rule and multiplies by a minor that equals one at the point. `Subbundle` passes from the local generators and rank formula to an algebraic subbundle. The root file derives full row rank from independence of the compact periods and uses their dual continuation to prove regularity.
