# Betti numbers and the first page of the Hodge spectral sequence

`SharpPeriods.PureRank.verified` proves the inequality between the Betti number in each degree and the sum of the horizontal form cohomology dimensions in that degree. Simultaneous equality is equivalent to strictness of the total differential for the intrinsic Hodge filtration. The hypotheses require the horizontal cohomology groups to be finite dimensional. The comparison with scheme Betti numbers uses the established perfect integration for a smooth pair.

* `Edge` exhibits each graded piece in cohomology as a quotient of the subspace of first-page classes that lift to actual cocycles. Equality of finite dimensions therefore forces all such lifts.
* `Rows` identifies the first page with the horizontal cohomology of forms and sums the bounds. It proves that equality in a given degree forces lifting in that degree.
* The main module transfers the criterion to schemes and their complex Betti spaces.

No Hodge symmetry or degeneration is assumed in the inequality.
