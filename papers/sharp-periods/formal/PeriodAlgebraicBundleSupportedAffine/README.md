# A pair specified by a ring and an ideal

Let `K` and `R` be finite type complex algebras with a compatible K-algebra structure on R. Take the actual morphism of spectra and the closed subscheme given by an ideal `I` of R.

`SharpPeriods.AlgebraicBundleSupportedAffine.verified` needs only the zero-ideal support condition on R and on the quotient by I for its atlas statement. `good` uses the kernel and surjectivity of the two coordinate ring maps in the one-open Čech cover. When the base is smooth and the relative Betti family is homologically stable, `comparison` identifies the intrinsic relative D-module with every regular algebraic realization by integration on the **original pair**. The choice of degree is arbitrary. `PeriodAlgebraicBundleSupportedPull` removes the base smoothness and stability assumptions by passing to strata.
