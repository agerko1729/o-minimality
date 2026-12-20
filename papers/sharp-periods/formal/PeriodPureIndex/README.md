# Integral meridian periods

`SharpPeriods.PureIndex.verified` identifies the image of the Betti lattice on the punctured surface under meridian evaluation with the **entire** subgroup of integer vectors of sum zero. Its kernel on this lattice is the image of integral cohomology of the compact surface. A smooth integral projective complex curve meets the connectedness requirement by the degree-zero comparison.

* `Log` glues the local continuous logarithms of a nonvanishing complex function. Subtraction of the coboundary of a pointwise logarithm and division by 2πi give an integral singular cocycle.
* `Order` computes the period at a puncture from a local coordinate power times a continuous unit.
* `Local` removes intermediate zeros when the powers cancel, and compares a translated coordinate with the intrinsic coordinate at its zero.
* `Pair` inserts a zero and a pole at two nearby points using a continuous cutoff. The bound on the cutoff excludes additional zeros.
* `Image` proves that the relation of being able to join two points by such functions has open and closed classes. Products and integral powers then realize every vector with sum zero.

The constructed functions only need to be continuous away from the punctures. This theorem concerns the full Betti lattice. It imposes no Hodge filtration condition on the integral lift.
