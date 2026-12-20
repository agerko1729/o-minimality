# Rational weight grades and polarizations

[`RationalHodge.verified`](Theorem.lean) compares a regular algebraic realization
of relative cohomology with the canonical one on the entire smooth stratum.
[Comparison](Comparison.lean) states the exact properties preserved by the
unique comparison. [Weights](Weights.lean) lists the additional hypotheses
on the supplied mixed structure. Each weight step is defined over the rational
Betti space, the graded conjugation fixes its rational points, and the
graded bilinear form takes rational values on them.

[Grade](Grade.lean) proves fullness of the actual integral subquotient
of a full lattice by rational subspaces. [Fractions](Fractions.lean)
identifies its rational points. [Naturality](Naturality.lean) shows that the
unique lattice conjugation restricts and descends. [Fiber](Fiber.lean) and
[Form](Form.lean) prove that the inverse dual of transport in relative singular
homology preserves the graded lattices, conjugations and bilinear forms.
[Uniform](Uniform.lean) gives one positive multiplier making the forms
integral in all degrees of the weight filtration on the entire finite-type
base. These results use the supplied Hodge filtration and graded
polarizations. They are independent of the proof of [Theorem 1.1](../PeriodTheorem11.lean).
