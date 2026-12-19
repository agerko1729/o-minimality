# Nilpotent thickenings and periods

The statements are in `SharpPeriods.Thickening`. On a finite
diagram of finite-type algebras over a Noetherian complex algebra,
`reduction A k` is a canonical linear isomorphism in every
cohomological degree. Its target uses the coordinate rings modulo
the radicals of the defining ideals. `horizontal` intertwines
the two formal Gauss–Manin actions. Two morphisms into a diagram
which agree modulo the radicals of its ideals induce the same
map on these classes.

[Cofinal](Cofinal.lean) constructs the inverse on completed
forms by reading a sufficiently high finite order. Given a
surjection on coordinate rings that respects the two ideals,
[Comparison](Comparison.lean) chooses common polynomial variables
and checks exactness on every column. The hypothesis
`Thick` only requires containment of a power of the pulled-back
ideal in the original ideal. The power can vary from chart to chart.
Over a Noetherian ring it suffices that the pulled-back ideal lie
in the original radical.

[Reduction](Reduction.lean) proves the horizontal isomorphism
on intrinsic cohomology, the homeomorphisms on complex points
and the equality of the actual ordinary period pairings after
changing the atlas. [Origin](Origin.lean) proves that mixed
geometric origin is equivalent for the two connections and
in particular for a diagram and its reduction. This last
statement uses a field of parameters with a differential
coordinate system.
