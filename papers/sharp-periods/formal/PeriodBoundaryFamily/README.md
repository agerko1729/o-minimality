# Families of pinched affine curves

The closed certificate is `SharpPeriods.BoundaryFamily.verified : SharpPeriods.BoundaryFamily.Claims`.

Start with an affine smooth complex base, a line with finitely many labeled pole sections removed and at least one labeled auxiliary section. All these sections are pairwise disjoint, expressed by invertibility of their differences on the base. An arbitrary function on the auxiliary labels specifies which sections to identify. Any subset of the resulting labels may be retained as relative marks, including the empty subset.

* `Algebra` constructs the equalizer ring of functions whose values agree within each group and the ideal of the retained sections. Interpolation proves finiteness of the map from the punctured line. Lying over and the complex Nullstellensatz give surjectivity on complex points.
* `Presentation` uses interpolation and the product of the equations of the auxiliary sections to identify the fibers of the finite map and the relative locus. This yields a stable pair and a mixed Tate system directly from the specified algebraic data.
* `Specialization` constructs a linear retraction over the base and identifies the kernel and range of specialization at a complex point.
* `Geometry` and `Marked` prove the scheme pullback squares for the pinched curve and the closed relative subscheme. The induced homeomorphism of complex points commutes with normalization and takes the relative set to the cut by the specialized ideal.
* `Theorem` proves flatness over the base. A complex fiber is formally smooth precisely when the identification function is injective. On each such fiber, smooth or singular, `Result.intrinsic` identifies the filtrations of the family with the intrinsic rational-curve filtrations of `DeligneRationalCurves` using the actual scheme fiber.

For relative degree one, `Result.periods` supplies the horizontal comparison, graded polarizations, algebraic transversality, C1 and C2 for every regular perverse realization. It also compares the limits with those of the marked normalization. The input contains no filtration, trivialization, transport or boundary assumption. The result concerns these families and their degree-one geometric systems. It does not identify arbitrary singular varieties or construct an ambient category of mixed Hodge modules.
