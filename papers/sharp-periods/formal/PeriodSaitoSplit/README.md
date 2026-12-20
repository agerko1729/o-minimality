# A boundary theorem for split variations of any Hodge type

[Theorem](Theorem.lean) applies to a graded-polarized mixed variation on the actual Betti lattice of any pair on a smooth stable base. Suppose each weight step admits a rational retraction preserving the Hodge filtration at each point. Both boundary tests hold, and every meromorphic disc has the unique mixed Hodge limit in every unipotent chart. There is no condition on the variation of the chosen splittings and no assumption of finite monodromy on the pure grades.

[Stalk](Stalk.lean) identifies the ordinary rational mixed Hodge structure, using opposition on exactly the specified integer weights. [Rigid](Rigid.lean) obtains one projector in the horizontal frame over the upper half-plane. [Residue](Residue.lean) proves that the projector commutes with deck transport and the logarithm. [Extension](Extension.lean) and [Admissible](Admissible.lean) establish local freeness of the double grades and relative monodromy. The [retraction lemmas](../PeriodWeightRetractions/README.md) explain how the pointwise choices yield a constant matrix.

The hypothesis concerns every ordinary fiber. General geometric mixed structures need not split over the rationals.
