# Gauss–Manin comparison on a smooth affine chart

`SharpPeriods.AlgebraicBundleCoherent.verified` proves the closed proposition
`Claims`. The input is a relatively smooth finite diagram of affine algebras
on a smooth coordinate chart. A `Model` includes a regular singular flat
algebraic bundle on a smooth target, a chart of that bundle with a map from
the base, and a comparison of transported diagram cycles with flat
covectors. It requires surjectivity on homology in degree `k+1` from the initial fiber to
the family over each path. No assumption of finite generation of the
relative cohomology on the whole chart is made.

* `Model.map` associates to each Kähler de Rham class the regular section
  with precisely its integrals. `Model.natural` identifies the comparison
  under Cartesian base change.
* `Model.iso` compares the two connections on principal opens where the
  Gauss–Manin construction supplies an explicit free basis. Rational
  full faithfulness for regular connections gives an algebraic
  isomorphism by duality.
* `Model.derivative` identifies the covariant derivative with the
  Gauss–Manin derivative, using the chain rule and generic freeness on
  every component.
* `Model.surjective` proves every regular section is represented on the
  entire chart. The ideal annihilating the cokernel contains a power of
  each generic denominator and is stable under differentiation. Its
  contraction to the polynomial coordinate ring is a nonzero
  differential ideal and therefore contains 1.
