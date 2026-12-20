# Separating the added point components

`SharpPeriods.BoundaryPointLocus.verified : SharpPeriods.BoundaryPointLocus.Claims` gives a common principal open of an integral affine base, independent of the choice of marking. In every reduced complex fiber over this open, the auxiliary closed locus of `PeriodBoundaryPointBranches` is finite and open. Adding it to any marking adds only finitely many isolated points.

For each selected minimal prime, the corresponding quotient embeds into a field algebraic over the base ring. `Separation` uses polynomial relations for each of a finite set of generators. An additional element separates this minimal prime from all others. Its relation has nonzero constant coefficient. Inverting a finite product of nonzero coefficients makes the specialized coordinates range over finite root sets and makes the component an open subset of its fiber.

`Theorem` applies this to an individual finite-type affine complex pair. The hypothesis allows points and rational curves outside the marking, with no restriction on components inside it. The result is a unique degree-one mixed Hodge structure compatible with line probes and forgetting additional marks, and vanishing of complex relative cohomology in all higher degrees.
