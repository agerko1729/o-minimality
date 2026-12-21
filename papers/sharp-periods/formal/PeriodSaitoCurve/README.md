# Admissibility and canonical extension weights on the original disc

`SaitoCurve.verified` applies to any accepted graded-polarizable mixed system for a regular realization of a geometric pair on a smooth stratum.

* `star` and `middle` are explicit filtrations of differential modules on the **original** curve germ. They use the nearby filtration computed from the residue at index one and the horizontal weights. The ambient Hodge filtrations are the uniquely generated ones of `BoundaryFiltered`.
* `Open` and `Image` are intrinsic tests on a candidate filtration. They use localization with the curve dimension shift, compatibility of Hodge, weight and V, existence of relative monodromy on every nearby V-grade with index in \((0,1]\), and strict support on weight grades together with relative monodromy on the exceptional vanishing space.
* On a given disc each intrinsic test has a unique solution exactly when [conditions (3.1.5) and (3.1.6)](https://arxiv.org/pdf/1605.00435#page=13) hold. Lean gives the solution, the relative weights at **every** positive index and simultaneous lifts to Hodge and weight steps on all V-grades. Equivalently, after fixing a unipotent power cover and the identification with nearby Betti cohomology, there is a unique rational limiting mixed Hodge structure with the gluing properties of `SaitoNearby`.
* Requiring the local construction only on algebraic arcs in affine charts is equivalent to the tests on all meromorphic discs.

This constructs the local filtered differential extensions from an admissible variation. The general construction from an arbitrary algebraic pair remains to be formalized. See [Saito, A young person's guide to mixed Hodge modules, §3 and Appendices B–C](https://arxiv.org/pdf/1605.00435).
