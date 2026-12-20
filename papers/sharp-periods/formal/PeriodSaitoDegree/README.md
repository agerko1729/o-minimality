# The Hodge degree before imposing admissibility

`data` reads the original integral-indexed weights, the normalized Betti logarithm and the limiting Hodge flag in an actual unipotent Deligne chart. The variation on the smooth stratum must be accepted.

The Hodge filtration has the same dimensions before and after specialization, simultaneously in all indices. The untwisted weight flag is constant. Symmetry of the polarized nearby grades therefore determines the degree of the limiting Hodge flag even if some double-graded ranks jump. `central_degree` and `stalk_degree` use neither boundary test.

`verified` identifies the existence statement of [SaitoExact](../PeriodSaitoExact/README.md) for these data with the two boundary tests on the given disc. This uses the pure limiting theorem of [SchmidDisc](../PeriodSchmidDisc/README.md).
