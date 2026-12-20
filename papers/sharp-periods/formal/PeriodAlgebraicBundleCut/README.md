# Specializing a smooth affine family

`SharpPeriods.AlgebraicBundleCut.verified` constructs a free relative cohomology model, in any fixed total degree, over a nonempty principal open of a smooth irreducible coordinate base. It proves that integration of the chosen basis gives bijective coordinates on ordinary complex homology at **every** point of that open.

* `Forms.lean` proves boundedness, projectivity and flatness of modules of smooth Kähler forms. For a principal coordinate quotient, it shows directly on the universal alternating symbols that the kernel of pullback is exactly the multiples of the parameter.
* `Slice.lean` proves specialization of a basis along a regular coordinate cut by the short exact sequence of complexes. Freeness of the whole cohomology ensures that the connecting map vanishes.
* `Open.lean` handles principal localizations. Finite dimension in form degree and finitely many nodes give a common denominator for all components of a cochain. Clearing denominators of cycles and primitives then computes localization on cohomology.
* `Fiber.lean` specializes through the smooth slices and final principal open supplied by `PeriodSpecializationEtale`. The Cartesian map of diagrams identifies the final points with the original fiber. Absolute de Rham comparison on the resulting smooth affine diagram identifies the homology coordinates with integration. The Weyl action gives generic freeness for both the entire cohomology and the selected degree.
* The root packages the two bases and the base differential coordinates as `Ready`. Its `row` is a linear equivalence, including in rank zero.

Freeness and constant rank are obtained after shrinking. The result makes no such claim at the excluded points. Horizontality of this fiberwise identification is a separate question.
