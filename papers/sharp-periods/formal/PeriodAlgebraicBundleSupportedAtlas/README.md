# Local affine criteria for the original family

`SharpPeriods.AlgebraicBundleSupportedAtlas.Around p i` asks for one suitable atlas on some affine neighborhood of each scheme point of the base. In this atlas the coordinate ring of each nonempty Čech intersection and each intersection with the closed marking must satisfy `AlgebraicBundleMotion.Supported` at the zero ideal. No compatible contraction of the entire diagram is required.

`Cartesian.good` derives the affine algebra pushouts from actual Cartesian scheme squares. `admits` uses the inverse images of the chosen cover for a change of affine base patch. `chart` gives bijectivity on a chart equipped with a frame.

`verified` proves that, on a smooth base where the relative Betti family is homologically stable, integration induces a unique isomorphism of left algebraic D-modules from the intrinsic completed relative sheaf to any regular algebraic realization. The morphism to the base must be separated and locally of finite type. Finiteness of the total space over ℂ and the closed marking are carried by `GeometricPeriods.Pair`. The conclusion is on the **original family on the entire specified base**. For a partition of a base that may fail stability, see `PeriodAlgebraicBundleSupportedPull`.
