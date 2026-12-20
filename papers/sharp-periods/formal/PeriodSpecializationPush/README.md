# Arithmeticity of coordinate integration and restriction

`SharpPeriods.SpecializationPush.verified : Claims` proves the
[conic Frobenius criterion](../PeriodSpecializationCenter/README.md)
for both cohomology groups of the two-term complex defined by
one coordinate derivative, and also for both groups when the map
is multiplication by that coordinate. The coefficient field has
characteristic zero. The input module need not be holonomic.

* `relation` expands a homogeneous relation in one additional
  generator. Each horizontal coefficient on its support is
  nonzero and homogeneous.
* `Axis.divisible` multiplies the coefficient at the greatest
  positive-axis power by the coefficient at the least negative-axis
  power. These give the two tests in the
  [integral weight filtration](../PeriodSpecializationTails/README.md).
  One finite model contains both sets of prime-divisibility witnesses.
* `Axis.output` and `Axis.push` pass the degree-zero witness through
  a horizontal surjection killing the relative differential. Euler
  acts as minus the identity after projection, so the witness lies
  in a finitely generated horizontal model.
* `Axis.injective` proves uniqueness of polynomial expansions in
  the complementary coordinate on the kernel. `Axis.capture`
  bounds all their coefficients inside a horizontal model by
  intersecting the ambient integral model with the polynomial
  submodule. `Axis.sub` then reads off any one nonzero coefficient.
* `kernel`, `cokernel`, `restrict_ker` and `restrict_coker` use
  the actual horizontal Weyl actions on the two kernels and quotients.

The criterion is proved separately for each fixed section, with a
model independent of p. The proof avoids any base-change assumption
on integral relative de Rham cohomology. It concerns the algebraic
operators and does not identify topological period pairings.
