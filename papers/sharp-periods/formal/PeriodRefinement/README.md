# Refinement and the completed de Rham pairing

Import `PeriodRefinement`. The namespace is
`SharpPeriods.Refinement`.

* `total_D` proves that the signed change of indices commutes
  with the differential. The function assigning a coarse chart to
  each fine chart need not be injective or preserve the order.
* `pull` is the refinement on completed cohomology for a commuting
  family of algebra maps preserving the ideals.
* `Matches.same` identifies the ordinary pairings whenever the
  algebra maps induce the inclusions on complex points. It
  initially assumes only that the ambient chart embeddings agree
  under these maps. On each fiber it derives the required cover
  refinement and semialgebraicity of the maps on tame simplices.
* `intrinsic` refines the embedding-independent classes of
  a diagram of singular rings.
* `intrinsic_compares` compares this operation with refinement
  computed using any smooth ambient lift compatible modulo
  the corresponding ideals. `intrinsic_bijective` transfers
  a cohomology isomorphism from such a lift.
* `verified` identifies the restriction and the entire ordinary
  period pairing of the intrinsic refinement.

The signed index map is dual to the map on Čech chains. Repeated
coarse indices give weight zero. The horizontal identity follows
from the alternating face identity and the vertical one from
preservation of the intersection degree when the weight is nonzero.
Evaluation agrees first on smooth germs, then almost everywhere
on tame simplices. Relative singular homology is recovered by
the Čech comparison.

This comparison preserves periods for any refinement with the stated
maps. Bijectivity on algebraic classes requires a separate argument
for a given system of covers.
