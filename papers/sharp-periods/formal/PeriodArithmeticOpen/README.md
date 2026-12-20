# Testing arithmeticity on a dense open

`SharpPeriods.ArithmeticOpen.verified` includes the equivalence between global nilpotence of a flat bundle on a smooth complex scheme and existence of one arithmetic chart containing each generic point. An affine cover of a dense open with such charts suffices. If the local solution sheaves of two bundles are isomorphic and the first is globally nilpotent, regular singularity of the second is equivalent to its global nilpotence.

* `Prime` gives the Frobenius chain rule with an ordinary derivative in the target. It suffices to know vanishing of the prime derivatives of the finitely many transferred coordinates.
* `Transfer` spreads the relation between source and target over one differential ring. The ordinary derivations on a finite extension of a rational function field are controlled on finitely many elements by separability.
* `Generic` specializes a chart at any field-valued point in its domain, in arbitrary algebraic differential coordinates. The generic points of a locally Noetherian scheme belong to every dense open.
* `Theorem` transports a frame across an algebraic isomorphism and uses `PeriodRationalMorphism` to recover such an isomorphism from the local solutions.

The comparison in this module is an isomorphism over the whole base. The locality statement concerns the chart equations of the specified algebraic connection. The results are qualitative.
