# Ordinary connections and unipotent nearby cycles

[`SharpPeriods.SpecializationSmooth.verified : Claims`](Theorem.lean)
identifies the algebraic module on a smooth hypersurface obtained from
the unipotent graph grade. It also identifies the actions of tangent
vector fields. The input is the graph filtration, its positive
strictness and its discreteness below grade one. The ambient source
module is finite over the ring of functions.

* [Ordinary](Ordinary.lean) starts at a sufficiently low step where
  the exhaustive filtration contains every generator. A normal
  derivative on the ordinary module makes the Euler image divisible
  by the equation. On each grade below one, the scalar shift is
  invertible, so nilpotence forces the next step to equal the whole
  module. The strict positive shift then identifies the sections above
  grade one with multiples of the equation.
* [Restriction](Restriction.lean) forms the unipotent graph grade
  using finite normal jets and takes the kernel of the source equation.
  Every element of this kernel comes from a constant jet. Normal
  derivatives can be removed successively without changing its class.
  The resulting isomorphism is canonical on sections modulo the
  equation.
* [Action](Action.lean) descends tangential operators through the
  graph quotient. [Theorem](Theorem.lean) proves the comparison with
  any model of the restriction intertwines these operators.

For the graph and unipotent nearby-cycle conventions see
[Saito, *A young person's guide to mixed Hodge modules*, §§2.1, B.3
and B.6](https://arxiv.org/pdf/1605.00435). This calculation concerns
the differential module and does not assert a comparison with the
topological nearby-cycle functor for arbitrary singular sheaves.
