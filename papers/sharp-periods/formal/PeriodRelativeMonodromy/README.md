# Relative monodromy over commutative rings

`SharpPeriods.RelativeMonodromy.verified` proves existence and uniqueness of the relative monodromy filtration for a nilpotent endomorphism when the initial finite weight filtration admits commuting projections. It allows arbitrary nondecreasing integer centers. In a second result, functoriality and uniqueness hold between any two objects having relative filtrations, without requiring projections.

- `Centered` constructs the centered filtration using the images under powers of N of kernels of higher powers. It proves finite bounds, the degree shift by two and the opposite-grade identities.
- `Weight` takes a sum over initial weight steps of their intersections with shifted centered steps. Commuting projections isolate each successive weight quotient.
- `Relative` verifies the defining axioms and constructs the maps on double-graded subquotients. Each power of N is a bijection from the grade as far above the specified center to the grade equally far below it.
- `Unique` proves preservation by every additive map respecting the initial weights and commuting with N. The proof improves a finite bound on the shift, by induction on the weight and descending induction on the degree. The identity map gives uniqueness.

The existence proof makes a specific splitting hypothesis. General relative filtrations need not exist. On the graph-specialization grades of a smooth mixed realization the required projections are obtained from the coefficient flags.
