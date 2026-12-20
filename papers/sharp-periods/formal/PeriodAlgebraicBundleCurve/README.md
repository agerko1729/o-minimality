# The differential equation of an affine family

The closed statement `SharpPeriods.AlgebraicBundleCurve.Claims` is proved by `verified`.

For any smooth affine coordinate sheet over ℂ with a chosen first coordinate and any additional finite set of forbidden values, `exists_family` constructs a nonzero polynomial and a family after inverting its value in the affine algebra. `Arrow.dense`, `Arrow.torsion` and `Arrow.frame` prove localization of actual relative cohomology by clearing denominators in alternating cochains and coboundaries.

`Family.bijective` identifies the localized relative cohomology with the free module of rows over the punctured line. `Family.correction` computes the derivative of each representative as the representative of its covariant derivative plus an explicitly chosen relative coboundary. `Family.connection` gives the induced Gauss–Manin operator. `Family.nilpotent` proves global nilpotence of the generic matrix using the integral Weyl criterion on the localized sheet. These results impose no regularity or monodromy condition on the input.

`Family.realize` converts any pole-free rational row on the punctured line into an algebraic row on the localization. `Family.solves` and `Family.integrate` identify the algebraic and analytic differential equations, with the matrix acting on the right.

`Cone` and `Excision` supply exact cyclic sequences for relative cochains, the comparison lemma for a commuting square, and the equivalence of excision and Mayer–Vietoris for that square. These are linear-algebraic statements. The comparison with the Betti cohomology of a sheet requires additional work.
