# Strict comparison for mixed Hodge structures

[`MixedStrictness.verified`](Theorem.lean) treats two independently
specified mixed structures whose integer weights agree in increasing
order. Their Hodge index ranges may differ. For two regular algebraic
realizations of the same relative Betti system, there is a unique strict
comparison exactly when the weight and Hodge filtrations of the first
are included in those of the second on Betti fibers. For the underlying
comparison, inclusions of the two filtrations on affine opens also
suffice. Strictness means equality on every open, including the induced
steps on graded pieces.

* [Intersection](Intersection.lean) and [Fiber](Fiber.lean) prove that
  taking the induced Hodge filtration commutes with evaluation at
  each complex point. Any vector in an intersection of a weight and
  Hodge step lifts locally to a section in their intersection. The
  proof descends through the weight flag using a [local splitting](Vanishing.lean).
* [Graded](Graded.lean) proves opposition on each quotient with
  respect to the real structure of the geometric lattice. The weight
  is twice the offset plus the length of the Hodge grading.
* [Opposition](Opposition.lean), [Reduction](Reduction.lean) and
  [Image](Image.lean) prove strictness by constructing functorial
  complements and lifting through the weight filtration.
* [Morphism](Morphism.lean) gives strictness for any rational linear
  map respecting both filtrations, including their intersections.
  [Comparison](Comparison.lean) applies it to the common Betti system.

The one-way inclusions are essential when comparing independently
specified filtrations. [RationalHodge](../PeriodRationalHodge/README.md)
transports the given filtrations and polarizations to the canonical
bundle without requiring a second set of choices.
