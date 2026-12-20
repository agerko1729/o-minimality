# The actual nearby monodromy eigenspaces

`SharpPeriods.BoundaryCycles.verified : SharpPeriods.BoundaryCycles.Claims` compares the rational \(V\)-grades of the localized connection with the nearby cohomology of the specified smooth realization. The indexing and logarithm sign agree with the left-module convention in [Saito, Appendix B.6](https://arxiv.org/pdf/1605.00435).

* `Phase` computes the character of a meromorphic section under a fractional turn, reduces it in the logarithmic gauge and compares generalized eigenspaces under inverse transport.
* `Betti` identifies the image of every supported grade with the entire generalized eigenspace. Reconstruction on the covered central fiber and independence of distinct generalized eigenspaces prove surjectivity. For \(0<\alpha\le1\), `comparison` gives an isomorphism onto the \(\exp(-2\pi i\alpha)\) generalized eigenspace of the actual cohomology loop. The isomorphism matches the normalized logarithm, the untwisted limiting Hodge spaces, the weight filtration and the relative filtration when it exists. It includes the zero-dimensional case.
* `Theorem` replaces a cover chosen for each arc with `RelativeBetti.Monodromy.exponent r`, the common multiple determined by the integral system in rank \(r\). The nilpotent operator on each grade has \(r\)-th power zero. `Test` uses finitely many indices, the finite set of Hodge levels `BoundaryTesting.slots`, and the relative monodromy inclusions for powers \(1\le j<r\). `detect` gives the universal mixed tests if and only if these tests pass on all algebraic arcs. This bounds the number of tests on each arc.

The target is a comparison of finite-dimensional nearby spaces on a disc. It does not construct a perverse nearby-cycles functor on arbitrary singular bases.
