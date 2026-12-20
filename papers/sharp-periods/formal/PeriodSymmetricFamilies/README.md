# Varying projective curves with independent fiberwise symmetries

[Theorem](Theorem.lean) constructs the graded-polarized variation and proves both boundary tests on a finite simultaneous partition through any given degree. The base is affine of finite type over ℂ. The separated family is smooth of relative dimension one with integral projective fibers, and the marked complex set in each fiber is finite.

In each fiber it suffices to have at most one marked point, zero absolute first cohomology, or an algebraic endomorphism fixing the marks and having no fixed vectors in the absolute image of relative first cohomology. The choice can vary independently at every point. No isotriviality is required. [Partition](Partition.lean) also treats singular families with a simultaneous finite modification satisfying the criterion at the enlarged marking.

More generally [Transplant](Transplant.lean) transfers pointwise rational splitting to the actual restricted Betti systems in any degree. The inputs to the geometric criterion contain no limiting or horizontal structures. The proof combines [splitting by a symmetry](../PeriodSplitSymmetry/README.md), [horizontal rigidity](../PeriodSaitoSplit/README.md) and [reduction of the marking](../PeriodDeligneReducedSystems/README.md).
