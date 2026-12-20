# A single partition in every degree

`SharpPeriods.AlgebraicBundleSupportedPull.verified` proves that a locally supported affine atlas survives arbitrary base change to a locally finite type complex scheme. `Step` describes Cartesian schemes for the total space and the closed marking with a commuting map of pairs. `Step.diagram` and `Step.around` work with affine opens chosen independently on the two bases.

For a finite type complex pair and parameter scheme, assume that the projection is separated and locally of finite type and that the local support criterion of `PeriodAlgebraicBundleSupportedAtlas` holds. Then `stratified` gives one finite frontier partition of the base by smooth algebraic pieces. In every degree on each piece, integration gives the unique D-module isomorphism from the intrinsic relative cohomology sheaf to every regular realization of the Betti direct image. `affineStrata` takes its hypotheses directly on the two coordinate rings.

This partition result constructs the relative de Rham sheaf **after restricting the family**. It makes no claim that taking the original relative complex and tensoring its cohomology with the functions on a stratum gives that sheaf. If the original smooth base already has homological stability, `computes` gives the comparison on the **entire original family**.
