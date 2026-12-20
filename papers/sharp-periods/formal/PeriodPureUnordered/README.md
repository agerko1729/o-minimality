# Curves with unordered moving punctures

`SharpPeriods.PureUnordered.verified` treats a smooth quasi-compact base and a family that becomes a product with a smooth integral projective curve after a proper étale surjection. A closed subscheme finite étale over the base specifies the punctures. Their number must be constant. The `connected` field proves this automatically for a preconnected base.

* `complement` takes a quasi-compact ambient scheme locally of finite type over ℂ and constructs the open subscheme by removing the closed image. `any` accepts an open immersion from a quasi-compact scheme locally of finite type with the same image on complex points.
* `Ready.all` gives local topological products and canonical mixed structures in every cohomological degree. The result includes ordinary graded polarizations and admissibility in every interval containing the weights. In degree one these weights lie in [1, 2].
* `Complement` identifies the pulled-back open with a graph complement. `Products` orders the punctures by a finite étale cover, uses duality on the ordered product, and descends both the topological products and the variation.

There is no ordering hypothesis on the original family. The relative boundary has no complex points. Monodromy may permute punctures, and the theorem does not assert trivial deck action downstairs. The proper étale product presentation is a hypothesis on the projective family.
