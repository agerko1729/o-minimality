# Arithmetic specialization of a Weyl module

`SharpPeriods.SpecializationInitial.verified` certifies the Bernstein results of `PeriodSpecializationGraded` and two additional theorems. For a Weyl module in at least one variable, `criterion` transfers the conic Frobenius dependence of the original module to the associated graded of an exhaustive filtration generated in degree zero. Over an uncountable algebraically closed field of characteristic zero, `exists_rational` produces such an exhaustive filtration and a split rational Bernstein polynomial for any holonomic module satisfying the arithmetic criterion. Any prescribed finite set of sections can be included in the generating set.

* `Normal` uses the horizontal operators and normal Euler operator to close the generators, then applies normal shifts. The coordinate indexed by zero lowers the index by one. Its derivative raises it by one.
* `Words` constructs one integral model containing all the initial classes of a given integral filtration. Frobenius substitution in a monomial multiplies its normal weight by the prime.
* `Initial` passes the highest normal weight part of a relation to the graded module. Uniform saturation of the filtered pieces is needed because the index varies with the prime. The exceptional set may depend on the chosen vector and model, but works at **every** index.
* `Theorem` keeps a nonzero coefficient at the highest weight, preserves cotangent homogeneity and applies the graded Euler theorem.

The Bernstein roots are measured on the normal Euler operator plus the integer grade. The integer filtration here depends on generators. It does not, by itself, specify Hodge filtrations, a pure or mixed Hodge object, or topological nearby cycles.
