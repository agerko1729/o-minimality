# Intrinsic classes in a geometric Gauss–Manin bundle

Let `P` be a separated family of pairs on a smooth stratum with stable relative Betti comparison. The total space and marking may be singular. For an arbitrary Zariski open and an arbitrary section of the sheaf of intrinsic Hartshorne classes, `realizes` produces the unique algebraic bundle section of any regular-singular realization whose period agrees at every complex point and on every relative Betti cycle. `canonical` gives this conclusion for the [constructed Gauss–Manin bundle](../PeriodGeometricGlobal/README.md) at any shift.

The proof uses [resolution of finite weighted diagrams](../PeriodDiagramStack/README.md), [algebraization and pole removal](../PeriodAlgebraicBundleOrigin/README.md), and [comparison with actual Čech pairs](../PeriodAlgebraicBundleCech/README.md). It works on small connection charts inside the affine opens where the germ is represented. The section then glues over the original open. No compactness or affineness of this open is required.

`comparison` gives the unique map of sheaves of sets having that evaluation rule. `Realizes.restrict` and `Realizes.transfer` express compatibility with restriction and morphisms identifying two realizations. `transport` identifies the scalar continuation conditions for every parameter path and choice of cuts. The sheaf comparison here does not assert injectivity on formal classes.

`entire` also handles an arbitrary finite weighted diagram whose transport identifies it with the given family of pairs and whose initial fiber surjects onto homology along paths. The Čech case derives those conditions automatically. The closed proposition is `SharpPeriods.AlgebraicBundleClasses.Claims`, proved by `SharpPeriods.AlgebraicBundleClasses.verified`.
