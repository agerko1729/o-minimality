# Deligne comparison on the unreduced scheme fiber

`reduction` is a morphism from the spectrum of the algebra of functions on the reduced complex fiber to the original scheme-theoretic fiber. It is a closed immersion surjective on the underlying scheme points. The proof uses the constant-base relations, the identification on complex points and the Jacobson property. The two spaces have the same Krull dimension, and the inverse Betti comparison on the actual pair is exactly pullback by this morphism.

When the scheme fiber has dimension at most one, `agrees` proves equality on both filtrations in every degree under the canonical integral comparison. No smoothness, reducedness or rationality of this fiber is required. In degree one, `exact'` identifies the intrinsic computation on any ready reduced affine pair with the Deligne filtrations on the original scheme fiber.

`SharpPeriods.BoundaryFiberHodge.verified : SharpPeriods.BoundaryFiberHodge.Claims` also gives the dimension bound automatically when all reduced irreducible components are points or rational curves.
