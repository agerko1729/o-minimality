# Isotropy of the relative and logarithmic Hodge steps

`SharpPeriods.PureLinkHodge.verified` proves vanishing of the relative cup product when the relative class on the compact curve is represented by holomorphic primitives and the class on the open curve belongs to the logarithmic Hodge step.

* `Primitive` normalizes each holomorphic primitive p to vanish at its center. Multiplication by p cancels a possible simple pole of the logarithmic differential η there. The resulting local form admits a holomorphic primitive l. On an overlap the difference of two choices of l has differential equal to η times the constant difference of the choices of p.
* `isotropic` subtracts a relative coboundary so that the compact cocycle vanishes near the marking. On each local chart it constructs a singular one-cochain from the adjusted p, the open cocycle, and the endpoint difference of l. Its coboundary is the cup product locally. The overlap identity and a finite covering glue these cochains at the level of germs, proving that the global two-class vanishes.
