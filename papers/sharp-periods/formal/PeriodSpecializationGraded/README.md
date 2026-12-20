# Bernstein polynomials on the associated graded module

`SharpPeriods.SpecializationGraded.verified` is the closed certificate. An integer filtration is increasing. Multiplying by the normal coordinate lowers the index by one and normal differentiation raises it by one. Tangential Weyl operators preserve it.

* `Filtration` constructs the Weyl action on the direct sum of successive quotients. The map `mark j` agrees with the quotient map on the filtered subspace of index `j`.
* `Growth` compares the Bernstein growth of each finitely generated piece of the associated graded module with a growth estimate upstairs. This gives holonomicity without imposing any finiteness or exhaustion condition on the filtration.
* `Euler` constructs the grading operator. Adding it to the normal Euler operator gives an endomorphism commuting with all Weyl generators.
* `Theorem` uses the finite-length and scalar endomorphism results to produce one split annihilating polynomial. On grade `j` its argument is the normal Euler operator plus `j`. If the graded module satisfies the arithmetic Frobenius criterion, all roots may be chosen rational.

The last implication uses an arithmetic hypothesis on the **associated graded module**. The existence statement for a split polynomial has no arithmetic hypothesis. Both apply over uncountable algebraically closed fields of characteristic zero.
