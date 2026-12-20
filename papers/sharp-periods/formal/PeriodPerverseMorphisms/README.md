# Morphisms of geometric perverse realizations

[`PerverseMorphisms.verified`](Theorem.lean) gives the comparison on
morphisms. Fix two algebraic pairs over the same smooth Betti stratum
and two [regular realizations](../PeriodRelativeBettiRealization/Realization.lean)
with the same shift. A morphism between their complexified rational
perverse layers lifts to a *unique* algebraic morphism linear for the
full left actions of differential operators. The comparison uses the
two given derived isomorphisms and the chain map on analytic forms.
It respects identity and composition.

* [Dual](Dual.lean) and [Solutions](Solutions.lean) algebraize a map
  of solution sheaves. [Derived](Derived.lean) and [Perverse](Perverse.lean)
  prove bijectivity in the derived category.
* [Layers](Layers.lean) and [Bridge](Bridge.lean) identify the map
  induced on ordinary higher direct images, with the original shift
  and scalar extension. [Stalks](Stalks.lean) tests the square on all
  rational cohomology stalks. [Descent](Descent.lean) proves that a
  flat algebraic map descends uniquely to the rational perverse layer
  exactly when it maps the rational Betti space into the rational
  Betti space at each point.
* [Intrinsic](Intrinsic.lean) recovers the complex linear map on
  relative Betti cohomology from the rational sheaf morphism alone.
  [Mixed](Mixed.lean) treats independently specified, indexed,
  graded-polarizable rational structures. A rational morphism lifts
  to a filtered algebraic one precisely when it preserves the weight
  and Hodge flags on the Betti fibers. Its image is strict there for
  both flags, their intersections and the induced steps on weight
  grades. The map acts on all algebraic sections by the recovered
  Betti map at every point.

This is a full faithfulness theorem on smooth strata. The two
systems can come from different pairs and different cohomological
degrees. In the mixed statement both filtrations are input data.
