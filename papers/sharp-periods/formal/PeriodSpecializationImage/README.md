# Arithmeticity of relative affine de Rham cohomology

`SharpPeriods.SpecializationImage.verified : Claims` proves
preservation of the [conic Frobenius criterion](../PeriodSpecializationCenter/README.md)
under a segment of a horizontal exact sequence and under any
number of relative coordinate integrations.

* `forward` and `backward` transfer all sections in a fixed
  arithmetic model along an intertwining linear map. The backward
  statement works on the intersection with the image, using
  integral Noetherianity. `quotient` and `submodule` give the
  resulting inheritance laws in characteristic zero.
* `uniform` puts the witnesses for every section in a fixed
  differential model into a single larger model, simultaneously for
  every sufficiently large prime. The proof uses centrality of
  Frobenius powers and generation by finitely many sections.
* `extension` multiplies annihilators of the two outside modules
  when the kernel of the second arrow lies in the image of the
  first. No splitting or integral exactness is required.
* `projection` uses the [two-term theorem](../PeriodSpecializationPush/README.md)
  and the exact sequence of the mapping cone. `direct` iterates
  for every number of relative variables of an arbitrary square-zero
  Weyl-linear complex. `direct_terms` starts with the terms of the
  complex and `deRham` starts with an individual Weyl module.

The conclusion concerns the differential module on cohomology.
The identification of a geometric complex with this one and the
comparison with a topological pairing are separate tasks.
