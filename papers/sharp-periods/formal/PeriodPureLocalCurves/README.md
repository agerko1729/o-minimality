# Locally isotrivial punctured families

`SharpPeriods.PureLocalCurves.verified` removes the need for a single proper étale trivializing cover of the base in the stratified theorems. It applies over affine complex bases of finite type. For each scheme point of the base, a quasi-compact smooth base change whose image contains the point must make the ambient family a product with a smooth integral projective curve. The ambient family is separated and smooth of relative dimension one.

* `lift` proves a multisection theorem for a morphism locally of finite type to an integral affine base that reaches its generic point. Over a dense principal open, the morphism admits a section after finite étale surjective base change. The proof takes a closed point of the generic fiber using a maximal ideal and the finiteness theorem for fields of finite type. It spreads the image of the affine coordinate ring into a finite étale cover.
* `Trivialization` applies this construction on every integral base subvariety. A further common principal restriction gives finite étale presentations of the punctures and handles fibers removed in their entirety.
* `curves` concerns the actual scheme complement of an arbitrary closed subscheme. `marked` allows an open immersion with the same complex image and a relative marking empty, singleton or whole on each open fiber.
* `simultaneous` gives a common smooth partition for any finite collection of such families, subject to an additional selectable base condition. `Works` specifies the canonical admissible systems in every degree and local products for the absolute pairs.

The construction works across changes of puncture multiplicity and cardinality by stratifying the base. The Hodge structures on the strata are those of the original singular cohomology fibers, transported via their canonical identifications. Non-isotrivial ambient curves and several distinct relative marks on a connected open fiber are outside the scope of this theorem.
