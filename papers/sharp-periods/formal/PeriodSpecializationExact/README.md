# Restriction of a singular differential module

The entry point is `SharpPeriods.SpecializationExact.verified : Claims`.
For a left differential module `N` and a smooth equation `g`, it proves
the horizontal exact sequence

```text
0 → ker(g on N) → φ₁ N → ψ₁ N → N/gN → 0.
```

Here the middle objects are sections supported on the hypersurface in
graph grades zero and one. Their map is induced by the target coordinate
`t`. These are the underlying differential modules of unipotent vanishing
and nearby cycles and their variation in
[Saito, *A young person's guide to mixed Hodge modules*, (2.1.9) and §B.6](https://arxiv.org/pdf/1605.00435).
The Tate shift on the nearby object does not change the differential
module. The two end groups are the cohomology of the two-term algebraic
restriction complex with differential multiplication by `g`.

## Hypotheses

The graph has the strict rational specialization of
[PeriodSpecialization](../PeriodSpecialization/README.md) and discrete
steps below grade one. The ring is Noetherian, and the graph has a
tangential operator induced by an ambient normal derivative.
There is **no finiteness hypothesis on N**. The coherent increasing
filtration may have arbitrarily many nonzero steps. Multiplication by
`g` may have a kernel.

## Proof

* `Cokernel` uses the two Euler eigenvalues zero and minus one. The
  first detects the cokernel on grade one. The second shows that the
  preimage of grade one under multiplication by `g` lies in grade zero.
* `Positive` proves that the positive filtration has no `g`-torsion.
  Strictness makes its torsion divisible by `g` at a **fixed** coherent
  order. Noetherianity gives a uniform annihilator at that order.
* `Stage` trims the normal derivative order on the graph. Every section
  killed by the source equation at any rational grade comes from a constant
  representative at that grade.
* `Variation` builds all three maps in the sequence and computes their
  kernels and images. `Theorem` proves that each map commutes with
  tangential operators.

This computes the underlying principal restriction. It does not identify
a geometric direct image or construct a perverse sheaf.
