# Equivalence on one smooth stratum

[`MixedEquivalence.verified`](Theorem.lean) proves an equivalence
of categories in Lean. Fix the base, the cohomological shift and
the weight indices. On both sides the stable pair may vary. Each
object includes graded-polarized data at the specified indices.
Even with valid indices, a given pair may admit no such object.
For example, the degree-zero cohomology of a point with empty
marking has rank one. A single weight of one would require a
nondegenerate alternating form on that line.

* A [bundle object](Objects.lean) has a regular left differential
  module with the rational perverse comparison, algebraic filtrations
  and rational graded Hodge data. Its morphisms are horizontal
  algebraic maps preserving the two filtrations and the rational
  structure.
* A [Betti object](Objects.lean) has indexed rational graded Hodge
  data satisfying the [subspace criteria](../PeriodMixedFlags/README.md).
  Its morphisms are rational sheaf morphisms preserving the two
  subspace flags. They need not preserve integral lattices or be
  isometries for the chosen polarizations.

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
