# Spreading the normalization and the markings

[Theorem.lean](Theorem.lean) gives `SharpPeriods.BoundarySpreading.verified : Claims`. Given a complex affine family of finite type over a domain and [algebraic normalization data](../PeriodBoundaryAffine/README.md) in a field extending the base ring, some **finite** set of coefficients suffices. Every base-flat subalgebra of that field containing those coefficients admits normalization data for the family. The original family need not be flat.

[Basis.lean](Basis.lean) controls the kernel. One denominator kills the base torsion of the family ring. Once that denominator is invertible in a flat ring, every embedding of that ring remains injective after tensoring with the family ring. This lets nilpotence over the field descend without separate bounds on exponents.

[Line.lean](Line.lean) spreads the marking, the poles and regular functions. [Morphism.lean](Morphism.lean) descends the homomorphism. [Conductor.lean](Conductor.lean) certifies finiteness and the conductor property by a finite spanning family and its multiplication tables for the parameter and the inverse pole factors. [Theorem.lean](Theorem.lean) adds all equality, unit and divisibility tests. The filter `large` is simply a way to express that a finite set of field elements suffices.
