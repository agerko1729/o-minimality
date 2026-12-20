# Strict comparison of algebraic sections

[`MixedStalks.verified`](Theorem.lean) extends the [comparison of mixed morphisms](../PeriodPerverseMorphisms/README.md) from Betti fibers to algebraic sections. The source and target may be two different regular realizations of two different geometric systems, with given compatible integer weight indices. A rational morphism has a unique strict filtered lift exactly when it preserves the weight and Hodge flags on every Betti fiber.

## What strictness means

Take a weight step, a Hodge step, their intersection or an induced step on a weight grade. On every scheme stalk the image of the source step is the intersection of the target step with the whole image. The filtered image and its quotient in the target are free at every complex stalk.

On **every affine open** the same equality holds for algebraic sections. More precisely, a target section has a lift on the entire affine open in the specified source step if and only if it passes the image and filtration tests on every complex fiber of that open. On arbitrary opens the lift is local. In [exact sequences](Result.lean), the kernel of the following map can replace the whole image.

## Proof

* [Local](Local.lean) proves a split injectivity criterion after reduction of a finite module modulo the maximal ideal. [Fiber](Fiber.lean) identifies the residue of a bundle stalk by evaluation on all dual germs.
* [Differentiation](Differentiation.lean) differentiates relations modulo the image of a horizontal map. [Free](Free.lean) proves that the stalk cokernel is free at a complex point. [Selector](Selector.lean) extends a partial inverse to a Zariski neighborhood of any scheme point.
* [Tests](Tests.lean) lifts intersections of direct summands from the residue field. [Strict](Strict.lean) and [Points](Points.lean) use this criterion and mixed Hodge strictness to identify the image at every stalk.
* [Extension](Extension.lean) clears denominators of vector bundle sections. [Affine](Affine.lean) and [Detection](Detection.lean) use local lifts and linear fiber tests to produce affine lifts.
* [Mixed](Mixed.lean) applies the result to the rational perverse comparison. Both mixed structures are supplied. The general exactness and horizontal image criteria also apply to vector bundles without Hodge data.
