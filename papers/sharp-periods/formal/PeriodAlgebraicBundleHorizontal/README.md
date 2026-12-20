# Singular diagrams and the connection

The comparison on a smooth parameter chart sends a relative Kähler cocycle to the regular coordinates of its period functional. In a singular diagram a relative cocycle need not have a Gauss–Manin derivative in the ordinary Kähler complex. Whenever absolute cochains describe the derivative, `SharpPeriods.AlgebraicBundleHorizontal.derivative` proves the corresponding covariant derivative identity on the entire chart. Such cochains exist for the reduction of any intrinsic completed class by `AlgebraicBundleWitness.intrinsic`.

On an integral parameter chart, `detects` describes the kernel simultaneously for every class. Pick any simultaneous smooth affine resolution truncated at least two levels beyond the degree. A single dense principal open has smooth relative terms and a free total cohomology basis. The augmented relative class on this open uniquely determines the regular section. Two original classes give the same section exactly when their augmentations agree. The proof uses the actual ordinary singular homology comparison of the resolution.

- [Pull](Pull.lean) transports absolute witnesses through parameter localization and resolution augmentation. The latter proof uses both the face weights and the vertical signs.
- [Comparison](Comparison.lean) constructs the open, compares periods there and differentiates in a free smooth model.
- [The theorem](../PeriodAlgebraicBundleHorizontal.lean) descends the differential identity to the entire smooth base and packages both results in `verified : Claims`.

This does not assert that ordinary relative Kähler cohomology on a singular diagram commutes with base change or recovers all Betti classes.
