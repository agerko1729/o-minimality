# Integration on smooth affine sheets

The closed statement is `SharpPeriods.AlgebraicBundleStokes.Claims`, proved by `verified`.

`integrate` maps the algebraic exterior complex of a sheet to tame singular cochains of its complex points in any finite polynomial embedding. The map is defined on every subset. `Analytic.integrate` integrates forms with locally holomorphic coefficients on open subsets, and `analytic_eq` compares the two constructions.

`Integral.exists_field` constructs an ambient representative of each Kähler form for any reading of a commutative algebra by locally smooth functions on a real locus. It agrees with Kähler evaluation and exterior differentiation on analytic probes. `Integral.read_d` applies the tame simplex Stokes theorem to this representative. `Directions.sample` proves that the probe evaluations can be computed on coordinate arrays by the determinant formula. `Analytic.sampled` derives this formula for holomorphic coefficients by the chain rule.

`Model.compare` and `Model.center` give cochain identities under change of coordinates and restriction to a fiber. `square` is the commuting square for a morphism preserving the differential frame. `joined_iff` allows the comparison to be tested on a pair of vertical and transverse components.

This group constructs the integration map and proves its functoriality. It does not alone assert that it induces an isomorphism.
