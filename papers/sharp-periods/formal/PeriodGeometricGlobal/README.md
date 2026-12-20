# A Gauss–Manin bundle on the prescribed stratum

Start with a complex algebraic pair on a smooth stratum where the relative Betti comparisons are stable. The total space and the marking may be singular. The marking is closed.

[`image P d`](Image.lean) constructs an algebraic flat bundle and the shifted analytic de Rham comparison on the **whole** stratum. [Local existence](../PeriodGeometricAffine/README.md) and [gluing](../PeriodGeometricGlue/README.md) use the prescribed Betti transport. Global nilpotence proves regularity and rational exponents on curve tests, including places at infinity.

[`verified`](Theorem.lean) also compares the construction, uniquely, to every regular realization by an isomorphism of left algebraic differential modules matching the Betti pairings. Compatible base changes uniquely pull back local algebraic sections. The scalar language in [Language](Language.lean) is independent of the shift and of all regular choices. [Theorem 1.1](../PeriodTheorem11.lean) uses the [pure-dimensional language](../PeriodGeometricLanguage/README.md) with the shift equal to the dimension of the stratum. The two languages give the same definable sets with real parameters.
