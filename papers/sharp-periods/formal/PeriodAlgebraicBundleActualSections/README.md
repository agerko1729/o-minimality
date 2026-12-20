# A horizontal morphism from the original relative sheaf

`SharpPeriods.AlgebraicBundleActualSections.verified` starts with a separated morphism of finite type complex schemes and a closed marking. The base may be singular or nonreduced. The source in the theorem is the **original** intrinsic relative cohomology sheaf, with its canonical connection. The target is the scheme-module pushforward of a regular algebraic realization of the relative Betti direct image of the **pulled-back family** on a smooth homologically stable base.

`Correct` gives a unique morphism with the original integration pairing under the canonical fiber homology identification. The morphism intertwines covariant derivatives for every pair of related algebraic vector fields. `all` produces a single finite frontier partition for all degrees, with this result for every smooth finite type base mapping into a piece. There is no support condition on the original family.

- [Transfer](Transfer.lean) constructs the morphism of sheaves. It proves the derivative identity on the affine diagrams by detecting a derivation after étale restriction and applying naturality of the completed Gauss–Manin operator.
- [The scheme theorem](../PeriodAlgebraicBundleActualSections.lean) proves the global derivative equation by localization and combines it with the partition.

In this generality the comparison is a morphism. The hypotheses for a two-sided inverse on intrinsic classes appear in `PeriodAlgebraicBundleActualPairing`.
