# The two directions of the integral weight filtration

`SharpPeriods.SpecializationTails.verified : Claims` handles a
Weyl pair X, D commuting with finitely many horizontal operators.
Work over a Noetherian ring. Let B be generated under the horizontal
operators and the Euler operator XD. For an integer j, the shift
is the j-th power of X if j is nonnegative and the (−j)-th power
of D otherwise. The filtration V up to degree k is the sum of the
shifted copies of B for j at most k.

1. The kernels in B of the maps to the graded pieces form two
   increasing chains, one in each direction starting at zero.
   Both stabilize by [integral Noetherianity](../PeriodSpecializationOperators/README.md).
2. `Pair.pure` proves simultaneous p-saturation of every filtration
   step in their union for all sufficiently large primes.
   `Pair.extract` then reads off an extremal coefficient from a
   sum divisible by p.
3. `Pair.disjoint` uses the Weyl commutator to separate graded
   vectors killed by both bounded powers. The required bound on p
   depends only on the two stabilization indices.
4. `Pair.intersection` and `Pair.project` conclude divisibility
   modulo the range of D, with the quotient by p represented in B.

This is an integral weight filtration. The proof does not require
a rational Kashiwara–Malgrange filtration or separation of V at
negative infinity.
