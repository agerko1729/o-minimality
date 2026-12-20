# Stratifying arbitrary families of punctures

`SharpPeriods.PureUnorderedStrata.verified.product` starts with any closed subscheme of the product of an affine complex base of finite type and a smooth proper integral complex curve. It constructs the open complement and proves that a single finite partition of the base into smooth algebraic strata works in all cohomological degrees. The removed locus can have multiplicities, collisions, ramification and whole fibers. The `any` field extends this to separated smooth curve families trivialized by a proper étale surjection, given an open immersion with the complementary image on complex points.

* In `Removal`, the dense open construction on each integral base subvariety either finds a finite étale presentation of the punctures or recognizes the whole fiber as removed. Noetherian induction gives the partition. The finite étale presentation has constant degree there.
* `Intrinsic` identifies the original fiber structures of `DeligneCurveBase` on the restricted family with the filtrations computed from any smooth compactification. If the open is empty the Betti groups vanish.
* `Systems` gives local topological products and `PureGraphCurves.Result` on the original transported fiber structures. This includes graded polarizations, ordinary comparison and admissibility in every interval containing the weights. The boundary tests apply to the variation on each stratum.

The open family has empty relative marking. The results allow branching and variation of the number of punctures across strata. They keep the proper ambient family isotrivial.
