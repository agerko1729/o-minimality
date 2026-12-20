# The analytic de Rham comparison for the intrinsic scheme sheaf

`SharpPeriods.AlgebraicBundleActual.Actual P d` refers to the intrinsic sheaf of completed relative classes of the given family P, with its canonical flat connection. It asserts finite local freeness, the derived analytic de Rham comparison with the relative Betti cohomology sheaf shifted by d, global nilpotence, regular singularities and rational residue exponents on curve tests. The identity on the given module computes the period of every intrinsic section on every open.

`matrix` transfers the connection equation through a scheme module isomorphism. `transport` proves both directions of the correspondence of horizontal germs. `image` takes the intrinsic module and the Gauss–Manin connection themselves as the module and connection of a `GeometricPeriods.Image`.

`verified` gives this realization on the **whole given family** under the local atlas condition, separatedness and local finite type. The smoothness and homological stability conditions are part of `GeometricPeriods.Pair`. It also proves that realization on the intrinsic module by integration in this sense is equivalent to the universal isomorphism statement `AlgebraicBundleSupportedPull.Computed`.
