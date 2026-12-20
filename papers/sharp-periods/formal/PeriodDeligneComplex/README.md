# The mixed Hodge complex theorem

`SharpPeriods.DeligneComplex.verified` proves `Claims`. The theorem is linear algebra on complexes. It uses ordinary cohomology of the successive weight subquotients. It needs no convergence or dimension bound on the cochain spaces.

* `Band` forms homogeneous cycles and boundaries in a quotient of nested subcomplexes and constructs the long exact sequence. A negative degree is zero.
* `Strict` proves strictness of the inclusion and projection on cohomology and gives a criterion for strictness of the differential on the extension.
* `Levels.Hypotheses` requires strictness of the Hodge filtration on each graded differential, and opposed flags in weight k+b+i on degree k of the ith weight layer. `Levels.Reality` specifies compatible conjugations on the terms of the long exact sequences.
* `Levels.Hypotheses.result` proves opposition at every stage by induction. In particular, `mixed` and `strict_total` apply to the original cohomology and differential when the final weight step is exhaustive. `weight_boundary` gives a primitive one weight step higher for every homogeneous boundary. `both` preserves its Hodge step as well. These are the boundary criteria for degeneration at E₂ in weight and E₁ in Hodge degree.
* `Passage` accepts zigzags of quasi-isomorphisms on the weight layers. It transfers a real structure from the Betti side. `Passage.total_weight` and `Passage.mixed` identify the weight filtration by its cocycles after comparison.

The integer b is the lowest allowed weight index on the cochains. The lowest possible cohomological weight in degree k is k+b. These statements include only the real structure and the two filtrations. Rationality of the weights, integrality and polarizability require separate arguments in geometric applications.
