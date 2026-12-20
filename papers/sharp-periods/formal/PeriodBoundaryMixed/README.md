# Boundary flags for a smooth mixed realization

`SharpPeriods.BoundaryMixed.verified` applies to any `PerverseMorphisms.Flags` on a regular realization of the rational relative direct image. It also applies to an accepted `MixedFlags.System`. The Betti flags are the specified flags throughout. Their local generators come from algebraic sections on actual bundle charts. Exhaustiveness and uniform bounds on the Hodge indices follow from purity on each weight grade.

A meromorphic punctured disc has an affine frame near the puncture. A logarithmic fundamental solution exists on every sufficiently small disc, with quasi-unipotent deck matrix. The theorem supplies normalized logarithmic charts and a power cover with nilpotent residue. The filtration steps in these charts extend as holomorphic subbundles. Their unique central fibers are computed by intersecting the meromorphic subspaces with the logarithmic lattice and reducing at the origin.

`Free` asks for free successive Hodge grades on every weight grade of this lattice. It is equivalent to a holomorphic basis adapted to the two actual flags, and to absence of any jump in the dimensions of their intersections. `C1` tests this condition on a unipotent cover for every chart describing the disc. The result is independent of the unipotent power chosen. `C2` tests relative monodromy on the rational stalk along every loop, using `AdmissibleBetti.All`. `Both` means that every meromorphic disc passes both tests.

The first condition on all meromorphic discs is equivalent to the algebraic curve test on every chart. One effective weight suffices for both conditions without any boundary hypothesis. These results describe the tests of a supplied smooth realization. They do not assert that every mixed filtration passes them.
