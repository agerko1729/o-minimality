# Relative derived direct image

[Cone](Cone.lean) and [Relative](Relative.lean) treat the shifted cone of a restriction map between sheaves. For an epimorphism its relative image is computed by resolving the kernel. [Flasque](Flasque.lean) proves acyclicity for the direct image and [Nat](Nat.lean) identifies its cohomology using a nonnegative flasque resolution.

[`DerivedImage.verified`](../PeriodDerivedImage.lean) records these statements. The [relative Betti construction](../PeriodRelativeBettiRealization/README.md) applies them to algebraic pairs.
