# Intrinsic base change on every Čech representative

`SharpPeriods.AlgebraicBundleActualPairing.verified` separates two questions about the intrinsic relative de Rham sheaf.

1. If integration identifies the cohomology sheaf of the **new family** with its regular Betti realization, there is a unique horizontal morphism from the original sheaf to the pushforward of the new sheaf. On every adapted open and every original representative this morphism is exactly the termwise algebraic change of the completed cohomology class.
2. If both families have smooth, homologically stable bases and both intrinsic sheaves compute their regular realizations, the adjoint map from the scheme-module pullback is an isomorphism. It obeys the covariant derivative chain rule and is uniquely characterized by the stated conditions.

[Pull](Pull.lean) proves `computes` and `faithful`, the two directions relating the termwise condition and period evaluation. `pulls` identifies the pullback isomorphism.

[The scheme theorem](../PeriodAlgebraicBundleActualPairing.lean) gives a single finite frontier partition in all degrees for the supported atlas class, including affine pairs that satisfy the two algebraic support tests. From the original family to any smooth algebraic base mapping into a piece, it yields the morphism in the first assertion. Starting on that restricted family it yields a shifted analytic de Rham realization of the intrinsic module and pullback isomorphisms as in the second assertion for every further smooth finite type base. It does not claim that the initial restriction is an isomorphism on an unstable original base.
