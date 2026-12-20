# Residues in the cohomology of affine sheets

`SharpPeriods.AlgebraicBundleLog.verified` proves the closed statement `Claims`. The result uses all exterior degrees together.

A `Puncture X Y a` is a change of sheet realizing localization at the first coordinate minus the scalar a. `openAt` is the canonical example. A relative cocycle in the cone of restriction consists of a closed form on X and a primitive of its restriction to Y. In coordinates a logarithmic primitive has vanishing first component and second component c divided by the translated coordinate. Its residue is c restricted to the fiber.

`Puncture.normalize` reduces arbitrary pole orders by subtracting a differential. It requires only that the second component of the differential has at most a simple pole. `Puncture.every` and `Puncture.all` produce logarithmic representatives on both sides. `Puncture.exact` and `Puncture.detects` identify exactness on either side. `Puncture.iso` gives the resulting linear Gysin isomorphism between fiber cohomology and relative cohomology of the localization map. `match_gysin` fixes the convention for representatives.

`Factor.polynomial` proves that properties invariant under isomorphisms and preserved on filling a single fiber can be extended across the zero set of any nonzero univariate polynomial over an algebraically closed field. This uses actual principal localizations and preserves the differential frame.

This group proves algebraic statements. It leaves identification with the topological Thom map and its normalization under integration to the comparison argument.
