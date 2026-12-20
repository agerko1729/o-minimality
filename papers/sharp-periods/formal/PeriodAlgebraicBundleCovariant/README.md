# The completed relative class and its covariant derivative

Fix an arbitrary algebraic pair on a smooth homologically stable stratum and a regular algebraic realization of its Betti direct image. Fix a connection chart and **any** intrinsic affine-cover presentation over that chart. `SharpPeriods.AlgebraicBundleCovariant.comparison` constructs a unique linear map from the completed relative de Rham cohomology into the sections of the realization. Its evaluations are exactly the intrinsic periods on every fiber. It intertwines the algebraic Gauss–Manin connection for every vector field and therefore also the full left action of algebraic differential operators.

The image and cokernel are finite projective on the chart. There is an algebraic linear splitting, with no claim that the splitting preserves the connection. The canonical isomorphism from cohomology modulo the kernel onto the image **does** preserve the connection. Where both members of the pair are smooth over the stratum the comparison itself is an isomorphism.

- [Operators](Operators.lean) uses absolute witnesses from the completed Čech cochains and the singular-diagram differential identity. Scalar extension of the coordinate identities gives the formula for arbitrary algebraic vector fields.
- [Image](Image.lean) constructs the submodule and quotient connections, proves projectivity and splitting, and describes the comparison at every germ of an intrinsic section. On an integral chart, `criterion` tests equality with any prescribed algebraic section by one cohomological equation on a dense smooth resolution. The same open tests every class and every section.
- [The main statements](../PeriodAlgebraicBundleCovariant.lean) include a closed package `verified : Claims` for arbitrary singular pairs, the smooth isomorphism, and the resolution tests for the image and kernel.

The construction imposes no smoothness, coherence or base-change assumption on the completed relative cohomology of a singular pair. The direct-summand conclusion concerns its image in the regular realization.
