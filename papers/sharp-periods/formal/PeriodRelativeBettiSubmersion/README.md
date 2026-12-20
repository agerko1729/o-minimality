# Čech descent for morphisms with convergent lifts

The closed target is `SharpPeriods.Hyperdescent.Submersion.verified` in [Morphism.lean](Morphism.lean). For a morphism of finite-type complex schemes, assume every convergent sequence in the target has a subsequence with convergent lifts in the source, including a lift of the specified limit. Then the augmentation of the Čech nerve on complex points induces an isomorphism on complex singular homology in every degree.

[Bounds.lean](Bounds.lean) deduces local compact refinements from the sequence condition. Affine coordinates on the mixed fiber products allow [Graph.lean](Graph.lean) to prove the relative deformation property used by [PeriodRelativeBettiNerve](../PeriodRelativeBettiNerve/README.md). The hypothesis is topological. There is no differential rank, properness or separatedness hypothesis. [PeriodRelativeBettiHyper](../PeriodRelativeBettiHyper/README.md) iterates the result over matching maps.
