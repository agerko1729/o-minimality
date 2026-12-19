# Relative Gauss–Manin cohomology

Import `PeriodFormalPair` for `SharpPeriods.FormalPair.verified`.
The cohomology is that of an arbitrary finite algebraic covering
over a field containing the complex numbers. The input may have
singular chart rings and arbitrary compatible ideals.

* `absolute A` uses the original ordinary charts and removes
  each relative chart by completing at the unit ideal.
  `closedPart A` is the absolute diagram of the closed part.
  `repeatPart A` has the same closed charts on both levels.
* `acyclic` proves vanishing on the repeated diagram using the
  unit coefficient of the cone arrow. A Cartesian square on
  completed forms then gives a long exact sequence.
* `exact_sequence`, `injective` and `horizontal` pass this
  sequence to the intrinsic polynomial presentations. The
  connecting map commutes with every derivation of the base.
  `natural` and `bijective` give naturality and the five-lemma
  comparison for morphisms of pairs.
* `origin` proves geometric origin in degree k from the ambient
  module in degree k and the closed part in degree k−1.
  `degree_zero` only needs the ambient module in degree zero.
* `Single.Presentation` refers to quotient presentations on the
  ordinary charts only. `Single.projective` and
  `Single.complementary` allow independent geometric presentations
  of the two absolute parts. `unrestricted` and `complementary`
  give analytic-language graph definability on semialgebraic cuts.

The sequence itself requires no smoothness. The geometric conclusion
requires geometric origin of the two absolute modules, for instance
from the indicated projective presentations.
