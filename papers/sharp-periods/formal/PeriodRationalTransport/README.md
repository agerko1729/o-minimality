`SharpPeriods.RationalTransport.verified` concerns two algebraic connections on finite locally free sheaves over the same smooth complex scheme. It compares their local systems of horizontal duals. The linear morphism acts on solution fibers, so its direction is contravariant on underlying bundles.

- `Sheaf` identifies three conditions on a family of linear maps. It respects local horizontal solutions, is continuous on their étalé spaces, or intertwines parallel transport on the fundamental groupoid. A fiberwise isomorphism satisfying these conditions has a horizontal inverse.
- `Monodromy` transfers the full analytic disc test `AlgebraicBundle.Quasi` along an isomorphism and compares deck matrices for two frames on a common disc.
- `Charts` constructs a simultaneous chart near every scheme point and proves transfer for injective and surjective morphisms of local systems.
- `Relations` allows an arbitrary subsystem followed by a quotient, specified by a graph in each pair of fibers that is compatible with parallel transport. A loop on an algebraic punctured disc acts on the graph by the two deck matrices. A power annihilating monodromy on the source annihilates it on the subquotient.
- `Theorem` combines the local system criteria. If the source satisfies the curve condition `Rational` and the receiving bundle is `RegularSingular`, the receiving bundle satisfies `Rational` and has `DefinableFrames`.

The curve condition tests every place of an algebraic curve, including places outside the base. The full `Quasi` condition also tests holomorphic punctured discs without any meromorphicity requirement. Its transfer along an isomorphism assumes that condition on one side. The curve theorem only needs monodromy on algebraic probes.
