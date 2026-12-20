# Generic dimension and actual scheme fibers

`SharpPeriods.BoundaryDimension.verified : SharpPeriods.BoundaryDimension.Claims` relates Krull dimension of the geometric generic affine algebra to dimension of the complex scheme fibers, over a finite type integral affine base.

* `Normalization` spreads a finite polynomial projection of the generic algebra. It records integral equations only for a finite set of algebra generators. A single denominator makes the tensor test injective on the flat auxiliary bases containing the needed coefficients. This preserves the monic equations.
* `Theorem` uses a finite étale cover and the specialized integral equations to bound dimensions on a dense principal open. It proves the converse using the semilinear comparison of a complex fiber and the reduced geometric generic algebra. The dimension of the unreduced fiber is the same as that of its reduction.

`attains` gives a complex fiber of the geometric generic dimension in every nonempty principal open. The statements include empty fibers and arbitrary finite upper bounds on dimension.
