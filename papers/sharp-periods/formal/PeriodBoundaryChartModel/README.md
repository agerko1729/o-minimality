# Intrinsic test for a relative rational curve

`SharpPeriods.BoundaryChartModel.verified : SharpPeriods.BoundaryChartModel.Claims` gives an affine model after every affine base change of an affine family morphism. The marking is the actual inverse image on complex points.

`At p i x` requires the scheme fiber to have Krull dimension at most one. It also requires each integral closed affine subscheme meeting the unmarked locus to be a point or to have rational function field. `iff_model` proves that, in any of the models, this second test reduces to the minimal primes of the reduced fiber outside the marking. Thus marked components may have higher genus. `whole_iff` and `wholly` show that, if all integral components are points or rational curves, the dimension bound follows.

The equivalence uses the complex Nullstellensatz, the dichotomy between minimal and maximal primes in dimension one, and factorization of reduced closed subschemes through a surjective closed immersion. No presentation or normalization of the individual components is needed as input.
