# Arithmetic holonomicity on every specialization grade

`SharpPeriods.SpecializationGrades.verified` proves that the tangential differential module of each rational V-grade of an arithmetic holonomic Weyl module is again arithmetic holonomic. The same holds on any finite band of V-steps. The result works on the [direct image under the graph](../PeriodSpecializationGraph/README.md) of any polynomial, and may be iterated.

* `Subspaces` gives transfer of the arithmetic and growth properties through differential submodules, images and extensions.
* `Restriction` gives the kernel of any fixed power of the normal coordinate and the cokernel of that coordinate minus one.
* `Degrees` shows that a homogeneous vector in the associated graded integer module vanishing under restriction at one must be killed by a power of the normal coordinate.
* `Bands` bounds that power uniformly on each homogeneous degree by its Euler spectrum. Restriction at one together with the bounded torsion result gives the assertion on that degree. Finite extensions then give entire bands.
* `Theorem` uses [uniqueness of the normalized filtration](../PeriodSpecializationCanonical/README.md) and spectral bounds to place each rational subquotient inside an integer band.

The resulting tangential Weyl action is on the genuine image of $V^a$ in the quotient by $V^{>a}$. The theorem does not assume arithmeticity of the resulting grade. It concerns the differential modules used for nearby and vanishing cycles. Geometric or topological identification of these functors is a further comparison problem.
