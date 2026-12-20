# The curve test including infinity

`SharpPeriods.SpecializationBoundary.verified : Claims` gives the
affine curve argument and its application to the actual covariant
derivatives of a free basis. The conclusion
`CurveTest.Test t (Variation.matrix P.connection d e)` concerns all
maps into the function field of a smooth algebraic curve and all
algebraic places in `CurveTest.Trait`. At each place it produces a
full, finite logarithmic lattice whose residue is annihilated by a
product of rational linear factors.

## Inputs

* [PeriodSpecializationModules](../PeriodSpecializationModules/README.md)
  supplies smooth products, unipotent nearby cycles and principal
  restrictions. The theorem also accepts the finite test for just
  the object at hand.
* `Boundary C` supplies an algebraic extension across the puncture
  of an affine curve with an étale coordinate. In `Across` the
  extension agrees by tensor pullback over the puncture. At the
  divisor it has a compatible rational graph specialization as in
  [PeriodSpecialization](../PeriodSpecialization/README.md).

These are requirements on the **algebraic differential module**.
A comparison of local systems on a punctured curve alone would
allow irregular algebraic extensions. A specialization on just
the original affine chart would not cover its infinity.

## Proof

1. [PeriodSpecializationTraits](../PeriodSpecializationTraits/README.md)
   realizes the place in a smooth affine curve and spreads the
   generic map to the punctured chart, even if the original
   parameter functions have poles at the place.
2. `Admitted.models` constructs the module on the puncture by
   operations along the graph of that map. The assumed extension
   is an actual module localization by `weighted`.
3. `Across.interval` constructs the finite filtration from its
   graph V-filtration, including the rational annihilators and
   the shift of the lattice by the parameter.
4. `Intertwines.regular` extends a lattice by the span of its
   images. The scalar error in the Euler action vanishes modulo
   the parameter. This preserves the same rational factors.
5. `intertwines` checks the chain rule in the étale curve
   coordinate. `at_trait` and `test` transport the filtration
   result to the Euler operator in the given frame.

The operations are the differential-module part of the tests in
[Saito, *Mixed Hodge Modules*, §§3.27 and 4.1–4.2](https://ems.press/journals/prims/articles/3552).
Neither the construction of the full mixed Hodge module category
nor a realization theorem for geometric direct images is asserted.
