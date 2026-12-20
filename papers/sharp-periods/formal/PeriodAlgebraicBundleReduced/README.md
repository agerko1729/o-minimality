# Comparison after reduction

`SharpPeriods.AlgebraicBundleReduced.verified` proves `Claims`. The base is a smooth stratum carrying the homologically locally constant pair of `GeometricPeriods.Pair`. The source morphism is separated and locally of finite type. No smoothness of the original terms, reducedness, or bound on the nilpotents is required.

- `SmoothReduction p` means that some surjective closed immersion from a reduced scheme into the source of `p` has smooth composite with `p`. Thus it asks for smoothness on the reduced scheme. `SmoothReduction.apply` proves independence of the chosen immersion.
- `intersections` transfers this hypothesis for the source and marked scheme to every affine intersection over each base chart. The proof works with actual scheme pullbacks and the quotient by the nilradical.
- `chart` and `comparison` use nilpotent invariance of completed de Rham cohomology, naturality under reduction and the unchanged Betti transport.
- `isomorphism` glues on any cofinal system of comparison charts. `reduction` gives the unique comparison of sheaves of algebraic left D-modules computing integration. It applies to every regular realization, including `GeometricGlobal.image`.

The smoothness hypothesis concerns the reduced source and marked scheme **over the stratum**.
