# Mixed comparison by holomorphic extension on arcs

[`HodgeArcs.verified`](Theorem.lean) characterizes which prescribed
Betti Hodge data come from algebraic filtered left modules. On a
smooth affine chart write a varying subspace in Plücker coordinates
in an algebraic frame. Assume it is holomorphic. An arc into the
chart is meromorphic if its affine generator coordinates are
meromorphic germs at zero. The arc may escape the chart at zero.
The value assigned at the center is irrelevant.

**Criterion.** The subspaces form an algebraic subbundle exactly
when, on every such punctured arc, their projective coordinates
extend holomorphically across zero. The test uses a local lift
nonzero at the center. It is equivalent to meromorphicity of
all the coordinate ratios and to the
[global definability test](../PeriodHodgeFlags/README.md).
There is no hypothesis of an algebraic filtration or of a
compactification. [Closure](Closure.lean) gives a sufficient local
condition in projective coordinates, allowing regular changes of
generators.

* To prove sufficiency, take the [preimages of coordinate
  lines](Lines.lean) under the affine étale chart. One
  [primitive element](Primitive.lean) separates their sheets
  away from a finite set. [Cramer's rule](Coordinates.lean)
  expresses every regular function in its powers.
* The [monic equation](Roots.lean) and
  [ramified roots](../PeriodHodgeRoots/README.md) produce
  [meromorphic lifts](Branches.lean) of every sheet. This
  verifies the [interpolation test](../PeriodHodgeCurves/README.md)
  at all missing points and at infinity.
* In the other direction a finite regular cover gives
  [meromorphic ratios](Ratios.lean). Removing common poles and
  zeros gives a [holomorphic projective lift](Lift.lean).

For indexed rational mixed data, also require increasing parallel
weights, decreasing Hodge steps, Griffiths transversality and
flat graded polarizations. [Variation](Variation.lean) proves
that these conditions together with the arc test are necessary
and sufficient for realization on **any** regular perverse period
bundle. The [equivalence of categories](../PeriodMixedEquivalence/README.md)
then recovers the given data. This criterion does not supply
canonical Betti Hodge flags for a general algebraic pair.
