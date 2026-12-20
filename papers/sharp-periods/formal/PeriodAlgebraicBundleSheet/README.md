# Complex points and analytic scalar functions

The closed statement is `SharpPeriods.AlgebraicBundleSheet.Claims`, proved by `verified`.

The coordinate functions of a sheet give a local homeomorphism from the complex points with their usual topology to complex coordinate space. `inverse` proves existence of a local inverse along which every algebra element evaluates analytically. Its proof inverts the full square polynomial Jacobian, sets the equation coordinates equal to zero, and uses the solution property to recover ring homomorphisms.

For any open subset of the points, `region` and `Domain.Scalar` define the algebra of functions locally holomorphic in the coordinates. Its partial derivatives do not depend on the local representatives, commute, and extend the original algebraic differential frame by `derivative`.

`frame` uses any chosen finite polynomial presentation for real semialgebraic coordinates. `preserves` and `pull` give cochain maps for affine morphisms. `center_bijective` and `puncture_bijective` identify the cohomology on the two loci with the tame cohomology of complex points of the quotient and localization algebras. `tube` applies the tubular neighborhood theorem to the actual coordinate projection.
