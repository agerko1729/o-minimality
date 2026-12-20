# Transverse equations for a principal open subset

`SharpPeriods.ApparentDivisor.verified` proves `Claims` on a smooth complex affine algebra with exact differential coordinates. Inside the open subset defined by a nonzerodivisor, one can choose a principal dense open whose defining equation is transverse in a finite spanning family of constant coordinate directions. `poly_shrink` gives the equation as a polynomial in the coordinates.

Here transversality means that the equation is a nonzerodivisor, its principal ideal is radical, and its directional derivative is regular modulo this ideal. It permits singular points of the divisor. `Transverse.jets` and `Transverse.uniform` turn sufficiently many vanishing jets at the points where the derivative is nonzero into divisibility by powers of the equation. The latter handles countably many tests at once.

The proof clears denominators in the finite-dimensional generic fiber and factors a coordinate polynomial. Each prime factor excludes a proper vector subspace of directions. Multiplication by its pullback is regular by flatness. The quotient embeds in the reduced étale algebra above the generic point of the factor. This proves radicality and cancellation, which persist under products of distinct factors. The construction has no effective degree estimates.
