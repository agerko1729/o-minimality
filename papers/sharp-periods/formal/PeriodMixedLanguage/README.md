# Theorem 1.1 with prescribed mixed Hodge data

[`MixedLanguage.verified`](Theorem.lean) proves two different
independence statements. Both use the actual rational perverse layer
of the relative direct image on a smooth stratum.

* For any condition on indexed rational Betti flags and graded
  polarizations, [the individual scalar generators agree](Graphs.lean).
  One definition ranges over filtered regular algebraic realizations
  with those data. The other uses the canonical period bundle and
  the [Betti criteria](../PeriodMixedFlags/README.md).
  [Recovery](Recover.lean) preserves the specified data. On reading
  an algebraic module, [normalization](Normalize.lean) uses the actual
  induced filtration even outside the finite range of a grade.
* Keep the scalar periods of [intrinsic de Rham sections](Intrinsic.lean)
  on locally trivial smooth affine absolute families. Adjoin **any**
  collection of individual graphs from regular perverse realizations,
  including an arbitrary selection with mixed Hodge data. The
  [definable sets, sharp filtrations and Theorem 1.1](Intermediate.lean)
  are unchanged. This result has no hypothesis of a mixed realization
  for every pair.

[Bijectivity of integration](../PeriodAlgebraicBundleIntrinsic/README.md)
identifies the intrinsic smooth generators one by one with the
[small smooth absolute language](../PeriodGeometricProducts/README.md).
It already defines all the period graphs. The regular comparison
bounds the additional generators by the full geometric language.
All these assertions allow real parameters.

The result does not assert equality of the *primitive graphs* of
every intermediate language, or the existence of geometric weight
and Hodge filtrations for arbitrary singular pairs.
