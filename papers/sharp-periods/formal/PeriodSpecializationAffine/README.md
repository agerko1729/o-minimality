# Graph specialization on a smooth affine base

`SharpPeriods.SpecializationAffine.verified` constructs the rational filtration on the graph of any regular function with coefficients in any finitely generated module with flat connection over a smooth complex algebra. It includes the étale change-of-ring theorem and gives strict positive division for projective coefficient modules with saturated flags. No global coordinate frame or hypothesis on the zero divisor is required.

- `Localization` clears denominators of jets and detects membership in a submodule by restriction to a finite principal cover.
- `Cover` compares two local scalar filtrations on a double localization. Intersecting their inverse images gives a submodule whose localization recovers each given step.
- `Glue` clears denominators of the local differential generators to prove global finite generation. It refines the jump grids to one common grid, takes a common nilpotence exponent at each grade, and proves positive division by checking membership locally.
- `Theorem` combines the scalar construction with the tensor formula and records uniqueness.

The existence statement concerns algebraic graph modules. It supplies no numerical bound on the grid denominator or generators.
