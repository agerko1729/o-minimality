# Cup duality for the open curve and its marked compactification

`SharpPeriods.PureLinkDual.verified` identifies H¹(U,ℂ) with the dual of H¹(X,D,ℂ) for a smooth integral open curve with smooth projective compactification X and puncture set D. The identification is evaluation of the relative cup product on an oriented primitive integral two-cycle. Such a cycle exists, and the theorem holds for each choice.

* `Algebra` proves nondegeneracy of the Riemann form and the dimension criterion for equality with a dual annihilator.
* `Perfect` tests an open class first against the endpoints and then against compact cohomology. The first test forces extension over D. The second forces the extended class to be zero. The two first Betti groups have the same dimension.
* `Filtrations` uses the actual Čech representatives and logarithmic isotropy. The two first Hodge steps have complementary dimensions, and the compact part annihilates the endpoint space.
* `actual` transports the duality to the Betti group of the given algebraic open curve. Its Wⱼ is the annihilator of W₁₋ⱼ on the relative group, and Fᵖ is the annihilator of F²⁻ᵖ. These are the filtrations of the dual twisted by ℚ(−1).

The pairing takes integer values on the two Betti lattices. The perfectness theorem is over ℂ. It does not prove integral unimodularity.
