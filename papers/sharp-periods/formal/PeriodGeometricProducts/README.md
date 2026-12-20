# Locally trivial families already generate all period-definable sets

[`GeometricProducts.verified`](Theorem.lean) proves Theorem 1.1 for two smaller classes of scalar graphs.

* `products` requires a local product of the whole topological pair at each base point. It drops the alternative criterion of homological stability.
* [`selection`](Families.lean) also requires a smooth affine morphism with affine base and empty marking. The base is smooth of pure dimension. These are absolute periods.

In both cases the underlying differential module is the regular realization constructed from the rational perverse layer. Each structure gives **the same definable sets with real parameters** as the full geometric period structure. Every sharp filtration for one works unchanged for the others. The theorem also applies to any selection of regular realizations containing at least one choice for each pair in the smaller smooth absolute class.

[Partition](Partition.lean) proves a simultaneous stratification result for any finite list of affine morphisms and closed subfamilies. On each stratum, pullback along a continuous map from a contractible metric space admits a single joint homeomorphism of the entire pair with a product. In particular the pair is locally trivial there. [Reduction](Reduction.lean) uses this fact to recover the sphere periods from smooth locally trivial families. [Choice](Choice.lean) proves the two inclusions by algebraic comparison.

For a general nonaffine morphism, the proof of [Betti stability](../PeriodRelativeBettiGeometric/README.md) uses simultaneous products on a finite cover. The single-homeomorphism conclusion in this guide assumes that the morphism is affine.
