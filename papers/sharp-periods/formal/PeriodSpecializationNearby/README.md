# Differential nearby and vanishing cycles

`SharpPeriods.SpecializationNearby.verified` combines [arithmetic specialization](../PeriodSpecializationGrades/README.md) with the functorial properties of any coherent rational left V-filtration in characteristic zero.

* `Exact` constructs the map induced by a differential morphism and proves that it preserves injections, surjections and exactness in the middle of a sequence.
* `Nilpotence` proves that $N_a=\partial_t t-a$ is horizontal and nilpotent on the whole grade at $a$. The filtration only requires local nilpotence. Noetherianity supplies one exponent for each grade. The induced maps commute with these operators.
* `Variation` constructs $t$ and $\partial_t$ between adjacent grades. Both are isomorphisms away from the jump between grades zero and one. At that jump the two compositions are the nilpotent operators on the respective grades.

These are statements on left differential modules. At the unipotent jump the algebraic canonical map is normal differentiation from grade one to grade zero and the variation map is multiplication by the coordinate in the opposite direction. The certificate uses the unscaled Euler nilpotent. It omits the Tate twist, the complex comparison factor and the comparison with topological nearby or vanishing cycles.
