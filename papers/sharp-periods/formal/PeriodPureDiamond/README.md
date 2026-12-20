# Degeneration and opposition from coherent cohomology

`SharpPeriods.PureDiamond.verified` applies to a smooth pair with compact ambient complex points. Assume horizontal form cohomology vanishes off the diagonal except in total degree one. In degree one assume finiteness and that the function cohomology dimension is at most the holomorphic form cohomology dimension. The total differential is strict, the resulting Betti filtrations are opposed to their integral conjugates in every degree, and there are integral polarizations in all degrees other than one. For an absolute smooth curve, the usual four coherent cohomology dimensions 1, g, g, 1 imply the full Hodge theorem of `PurePolar` including its degree-one cup form.

* `Dimension` lifts all first-page classes except possibly function classes in degree one. Detection of exact one-forms determines the dimension of the first step before any assumption of strictness. The lower bound by conjugation and the upper bound by the first page coincide, giving the missing lifts.
* `Curves` transfers detection and the lower bound from compact complex points by perfect integration. It gives the polarized curve theorem.
* The main module handles the remaining degrees by diagonal vanishing.

The hypotheses specify coherent row groups, with no input on Betti dimensions or strictness.
