# Isomorphism on smooth affine resolutions of singular pairs

For any finite-type complex scheme morphism, any closed subspace of the source, and any degree bound, `SharpPeriods.AlgebraicBundleHypercover.comparison_all` produces a finite frontier partition of the base. Each stratum comes with an explicit truncated smooth affine hypercover of the pair over an affine site of the base and a Cartesian restriction of its diagram to the stratum. One diagram and one partition work simultaneously in all degrees up to the bound.

In each degree the total relative Kähler cohomology of this diagram is canonically isomorphic to the global algebraic sections of **every** regular algebraic realization of the relative Betti direct image on the stratum. There is at least one arithmetic realization. The isomorphism is uniquely characterized by its periods on all actual fibers. It intertwines Gauss–Manin differentiation along an algebraic coordinate frame. The assertion concerns the whole constructed stratum. It also applies on a previously chosen chart when the hypercover has smooth relative terms and homologically stable nodes there, with no freeness hypothesis on total cohomology.

- [Chart](Chart.lean) proves the isomorphism on an entire stable smooth chart. Only the truncated range of relative homology comparisons is needed.
- [Sections](Sections.lean) compares all algebraic global sections, using the free direct image model, comparison of regular systems and uniqueness by complex-point evaluation.
- [Partition](Partition.lean) constructs simultaneous relative bases on a principal restriction of any chosen hypercover and then uses Noetherian induction.
- [The theorem](../PeriodAlgebraicBundleHypercover.lean) packages the unconditional and whole-chart conclusions in `verified : Claims`.

The source in this isomorphism is the total relative cohomology of the smooth hypercover. For completed forms on the original singular presentation, see [the image, kernel and derivative results](../PeriodAlgebraicBundleCovariant/README.md).
