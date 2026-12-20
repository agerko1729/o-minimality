# The mixed limit implies boundary admissibility

[The theorem](Theorem.lean) is local on any meromorphic disc in any smooth geometric stratum with an accepted variation. It identifies freeness of all double grades with symmetry of the limiting Hodge numbers on the original weight grades. Existence of a mixed Hodge limit with the relative monodromy weights and all original weight steps as mixed substructures **implies both** boundary conditions. Equivalently, the second boundary condition together with graded opposition implies the first, and there is a unique such limit.

[Nearby](Nearby.lean) derives the symmetry on the punctured disc from the graded polarizations. [Formal](Formal.lean) bounds each nearby intersection dimension by its special value. [Rigidity](Rigidity.lean) uses pairs of complementary indices in order of increasing weight. Symmetry at zero forces equality at every step. [Limit](Limit.lean) obtains that symmetry from the relative Lefschetz maps and graded opposition, using the integral conjugation in the actual Betti stalk.

This result does not infer graded opposition from mere quasi-unipotence or regular singularities. The [mixed reduction](../PeriodKashiwaraLimit/README.md) identifies the necessary pure input.
