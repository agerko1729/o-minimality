# Scheme pairs of moving marked lines

The grouped target is [`SharpPeriods.MarkedScheme.verified`](Theorem.lean). The input is a family of ordered marks and finite poles over a complex algebra. Differences of distinct sections are units.

[Boundary.lean](Boundary.lean) and [Joint.lean](Joint.lean) identify the actual scheme pair with the moving marked line by a jointly continuous homeomorphism, using the affine coordinate and the localization at the product of the pole factors. The boundary is a closed immersion. The pair admits local products on the whole base.

Over a smooth affine base, [Pair.lean](Pair.lean) constructs a geometric pair in the language of Theorem 1.1. Its weight steps are parallel and defined over the integral Betti lattice. [C2.lean](C2.lean) identifies the unique relative monodromy filtration on the rational derived-image stalk and on complex singular cohomology. This holds for every loop, whether or not it comes from a boundary disc.
