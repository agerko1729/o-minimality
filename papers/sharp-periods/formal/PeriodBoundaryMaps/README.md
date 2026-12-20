# Smooth mixed inverse images and admissibility

`SharpPeriods.BoundaryMaps.verified : SharpPeriods.BoundaryMaps.Claims` is the closed target.
Let `i` be an algebraic map of smooth bases, and let `C` identify the relative cycles over the source with the cycles of the target pair at its image, compatibly with continuation. This is the existing `GeometricComparison.Compatible` structure. Both realizations are regular geometric realizations.

* Given a rational comparison and an accepted mixed system on the target, `pull` constructs graded-polarizable algebraic module flags on the source. The two extracted Betti flags are the pullbacks of the specified ones. Admissibility of the target implies admissibility of this construction.
* For any two accepted systems with matching Betti flags, `disc` compares each condition on a meromorphic disc and its composite with the base map. A unique comparison of flat frames identifies the residues, the limiting Hodge and weight flags, and the relative monodromy filtration whenever it exists.
* `criterion` gives descent from any family of such comparisons whose base maps are locally of finite type and whose scheme images cover a dense open. All the source systems pass each test if and only if the target does. `descends` is the single-map version. `BoundaryDense.dense_cover` supplies the dense-open hypothesis for a quasi-compact dominant morphism locally of finite presentation.

## Proof

`Frames` compares horizontal germs on the upper half-plane using uniqueness in the actual Betti systems. The unique flat identification conjugates their deck transformations. This gives exact agreement in a common Deligne interval after the same ramification. The limits agree by uniqueness of extension of the subspaces. The unipotent chart computes the relative monodromy condition.

`Base` realizes the comparison along scheme-valued meromorphic field points and lifts generic tests after a power substitution. `Theorem` uses the existing algebraic inverse image and rational graded comparison to build the source system.

The admissibility descent theorem concerns prescribed compatible flags. It does not deduce the existence of target flags from arbitrary source flags.
