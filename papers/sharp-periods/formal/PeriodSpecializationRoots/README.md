# Normalization of rational Bernstein roots

`SharpPeriods.SpecializationRoots.verified` combines the arithmetic Bernstein certificate with a construction of the decreasing rational filtration on a left differential module. Its input is an exhaustive integer Weyl filtration with a split rational Bernstein polynomial. The construction itself uses only characteristic zero.

* `Spectral` treats products of shifted operators modulo a stable subspace. An unwanted root can be cancelled when the same vector is annihilated by a product missing that root.
* `Bounds` defines the rational step at index $a$ by permitting only roots at least $a-1$ modulo every integer step. Bernstein polynomial bounds place it between two integer steps. Normal multiplication and differentiation shift the index by $1$ and $-1$, respectively.
* `Rational` gives a common denominator for all jumps and uniform nilpotence of $t\partial_t-(a-1)$ on each grade. The structure `PreV` records these spectral laws, the differential action and exhaustiveness.
* `Theorem` proves an interval calculation for any such filtration. A map that respects the Euler action and is continuous for the two filtrations preserves every step.

The elementary construction also works when the integer filtration is not separated. Coherence over the differential operators of order zero in the normal filtration and division by the coordinate are separate properties.
