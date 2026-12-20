# Equivalence on one smooth stratum

[`MixedEquivalence.verified`](Theorem.lean) proves an equivalence
of categories in Lean. Fix the base, the cohomological shift and
the indexing of the weights. Both sides range over **all** relative
Betti systems of algebraic pairs on that base.

* A [bundle object](Objects.lean) has a regular left differential
  module with the rational perverse comparison, algebraic filtrations
  and rational graded Hodge data. Its morphisms are horizontal
  algebraic maps preserving the two filtrations and the rational
  structure.
* A [Betti object](Objects.lean) has indexed rational graded Hodge
  data satisfying the [subspace criteria](../PeriodMixedFlags/README.md).
  Its morphisms are rational sheaf morphisms preserving the two
  subspace flags. Morphisms need not be isometries for the chosen
  polarizations.

One [functor](Functors.lean) takes Betti fibers. Its inverse uses
the canonical regular realization of each relative direct image
and constructs its filtered left action. It recovers the prescribed
Betti data exactly. The [unit](Unit.lean) is the **unique** filtered
comparison inducing the identity on the rational local system.
The [counit](Counit.lean) is that identity. The lifts are
[strict](Strict.lean) on fibers, on scheme stalks and on sections
over affine opens. The diagram of derived comparison maps commutes.

This equivalence describes smooth objects with the specified
filtrations and graded polarizations. It does not define the
category of mixed Hodge modules on a singular base or assert that
every pair carries canonical mixed data.
