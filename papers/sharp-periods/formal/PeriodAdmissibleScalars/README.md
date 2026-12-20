# Changing coefficients in the relative monodromy criterion

[Theorem](Theorem.lean) proves that extension of the coefficient field
preserves and reflects the existence of the relative filtration. Each
step is the span of the image of the corresponding step over the
original field. Its preimage is that original step.

[Contraction](Contraction.lean) and [Reconstruction](Reconstruction.lean)
use compatible bases of the two finite-dimensional spaces. The degree
of the field extension may be infinite. Applying linear functionals to
the coefficients produces additive maps in the opposite direction.
They preserve the weights and commute with the operators. This proves
descent even for the individual obstruction tests and the intermediate
stages of the formula in [Expansion](Expansion.lean).

The closed declaration is `SharpPeriods.AdmissibleScalars.verified`.
