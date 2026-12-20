# Functoriality of the intrinsic Betti filtration

[`SharpPeriods.PureActions.verified`](../PeriodPureActions.lean) treats
arbitrary regular maps of smooth separated quasi-compact complex pairs
with closed marked parts. Pullback on actual singular cohomology preserves
the integral lattice and every canonical Hodge step. It is strict in a degree
when the two filtrations are opposed in that degree. The identity and
composition laws hold on the actual singular spaces.

* [Cycles](Cycles.lean) computes pullback in each affine intersection
  of a filtered Kähler representative. [Integration](Integration.lean)
  proves that the representative integrates to the pulled-back Betti class.
* [Regular](Regular.lean) constructs compatible finite affine covers for
  any regular map. An empty open in the source allows the chosen opens
  to cover the entire target even when the map is not surjective.
* [Functorial](Functorial.lean) characterizes the underlying continuous
  map by its action after including both fibers into the ambient schemes.
  This proves independence of the covers and the functor laws.
* [Glue](Glue.lean) constructs the unique regular map given by two compatible
  affine formulas. [Charts](Charts.lean) reads its pullback on forms
  in the given coordinate rings.

Strictness of the pullback means that the image of a step equals the
intersection of the full image with the corresponding target step.
This is distinct from strictness of the de Rham differential.
