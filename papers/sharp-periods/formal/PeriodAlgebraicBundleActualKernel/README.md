# Detecting equality of the original periods

For a separated morphism of finite type complex schemes with a closed marking, `SharpPeriods.AlgebraicBundleActualKernel.verified` constructs a finite frontier partition carrying regular realizations in all degrees. The base may be singular, nonreduced, or unstable. The kernel and independence theorems work for **any** such partition and choice of regular realizations.

On each Zariski open V of the original base, `Models.record` sends an original class to the tuple of its algebraic sections on the inverse images of V in the strata. `Models.equal` proves that two tuples agree precisely when the two original classes integrate to the same scalar on every relative homology class of every fiber over a complex point of V. In particular, `Models.zeroSet` identifies the kernel with the explicit intersection of the kernels of the original fiber evaluations.

`Models.unique` identifies this quotient of the original section module with the image of the tuple map. `Models.canonical` gives a unique linear equivalence between the images for any two choices, sending each tuple to the tuple of the same original section. `Models.preserves` shows that the common kernel is stable under vector fields admitting local lifts tangent to the pieces. The image here is the range of the map on sections over V. No assertion of surjectivity onto all tuples is made.

## Related comparison results

- [Original completed sections](../PeriodAlgebraicBundleActualSections/README.md) gives the unique horizontal morphism from the original relative sheaf into each direct image of a regular realization on a smooth Betti stratum.
- [Smooth hypercovers](../PeriodAlgebraicBundleHypercover/README.md) gives an isomorphism for the total relative cohomology of smooth affine resolutions of arbitrary singular pairs on a suitable partition.
- [Intrinsic pullback on representatives](../PeriodAlgebraicBundleActualPairing/README.md) gives the intrinsic isomorphism and its behavior under base change once integration computes the whole cohomology sheaf. The theorem constructs such strata for the supported affine atlas class.
- [Iterated cones](../PeriodAlgebraicBundleTower/README.md) and [unions with smooth intersections](../PeriodAlgebraicBundleIntersections/README.md) give sufficient geometric hypotheses for the stronger intrinsic result.
