# Independence of polynomial embeddings

Import `PeriodHomotopy`. The principal results are in
`SharpPeriods.Homotopy` and `SharpPeriods.Embeddings.Generators`.

* `Motion.homotopy` gives the homotopy identity on the adic
  completions for moving algebra homomorphisms preserving the
  ideals. `Square.completion` proves its naturality.
* `Flow.homotopy` gives the identity on the total Čech complex.
  `agree` shows that two substitutions from a compatible
  polynomial diagram which agree modulo the target ideals have
  identical actions on cohomology.
* `Generators.equivalence` applies to surjections of the original
  rings with exact inverse images of the ideals.
  `Generators.canonical`, `canonical_self` and `canonical_comp`
  identify all choices of polynomial embeddings coherently.
* `Cohomology`, `functor`, `pairing` and `bounded` apply directly
  to a diagram of finite-type algebras. `natural` and `independent`
  identify the ordinary period pairings under morphisms and changes
  of generators. `verified` collects the principal assertions.

## Proof

The module of differential forms has no norm in this argument.
`Curve` and `Track` describe sums of scalar functions times fixed
vectors. Testing against the algebraic dual suffices for the
fundamental theorem of calculus and preserves membership in a
submodule.

Contraction along a varying algebra map respects the defining
relations of the exterior algebra. Cartan's formula identifies
the derivative of pullback with the sum of the two compositions
of contraction with exterior differentiation. Integration gives
the difference of the endpoint maps. Contraction and its integral
preserve every ideal power, so the identity extends to compatible
adic reductions. A sign on each column cancels the two horizontal
terms in the total complex.

This proves independence among the compatible polynomial diagrams.
It does not require an isomorphism with Betti homology.
