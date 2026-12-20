# Holonomic specialization on a finite partition

`SharpPeriods.SpecializationStrata.verified : Claims` gives a simultaneous
partition of the spectrum of a smooth framed complex affine chart for
any finite list of objects admitting the
[categorical specialization operations](../PeriodSpecializationCategory/README.md).
The holonomicity assumption is the usual dimension bound on a good
filtration on integral framed charts. The same proof applies under
the weaker generic freeness hypothesis `FreeLocus`.

* `partition` uses Noetherian induction on the defining ideal,
  splitting a reducible locus into disjoint pieces.
* `start` constructs an integral smooth affine chart with an exact
  coframe in every irreducible closed subset meeting the specified
  principal open. The generic point is smooth over the perfect base field.
* `Family.points` proves unique lifting of every point with values
  in any extension field through a unique chart of the partition.
* `decompose` applies the restriction operation and
  [generic freeness](../PeriodSpecializationHolonomic/README.md)
  simultaneously. It also works on any principal open in any closed subset.
* `Ordinary.systems` supplies a free differential module computing
  each tensor pullback and satisfying the full algebraic curve test.
  `Ordinary.test` proves it for every horizontal realization in
  every coordinate system and every basis.

This is a finite disjoint partition by smooth locally closed affines.
No Whitney conditions or frontier conditions are imposed. The restriction
is the tensor pullback of the differential module. Comparison with
arbitrary derived pullbacks, and identification of a section with a
geometric period, require separate arguments.
