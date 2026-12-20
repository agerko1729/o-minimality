# Relative singular chains

[Relative.lean](Relative.lean) identifies the homological cone of an embedding with the relative singular chains of the target modulo chains supported on the image, up to quasi-isomorphism. [Square.lean](Square.lean) compares cones under a commutative square. These results use complex coefficients.

The scheme statement is `SharpPeriods.Hyperdescent.Coskeleton.computes` in [Scheme.lean](Scheme.lean). Take a morphism of two bounded truncated scheme hypercovers with the prescribed augmentation square. If the map of the augmented spaces embeds their complex points, projection from the cone on the two coskeleta represents every relative homology class and detects all boundaries. The passage back to finitely many affine terms is in [PeriodRelativeBettiResolve](../PeriodRelativeBettiResolve/README.md).
