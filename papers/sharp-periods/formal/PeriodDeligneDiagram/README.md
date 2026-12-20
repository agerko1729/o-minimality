# Filtrations on the total complex of a geometric diagram

`SharpPeriods.DeligneDiagram.verified` proves `Claims`. The complexes and maps are the blocks and partitions used for the comparison by integration in `PeriodAlgebraicBundleDiagram`.

The weight filtration on each node is indexed using total degree. An arrow must take a weight step into the preceding step at the target. Hodge steps are preserved. This is the usual shift of the weight filtration by the diagram degree. The signed vertical differential has the same cycles and boundaries on the associated graded as the unscaled node differentials.

* `Weights.split` identifies the cohomology of a weight grade with the product of the corresponding node groups. `Weights.member` identifies its filtration by filtered cocycles.
* `Maps.bridge` constructs the comparison on the total complex and each node from a diagram map inducing an isomorphism on the weight grades. Bridges compose and invert.
* `Conjugates.reality` constructs a real structure from coefficient conjugation on the nodes and real incidence weights.
* `Bridge.mixed` proves strictness of the total Hodge differential and opposition on weight grades after comparison. It requires the purity and strictness hypotheses **on the nodes only**.

These results allow internal weight filtrations on the nodes. For example a complex of logarithmic forms could have an internal filtration by the number of logarithmic factors. This group does not assert the existence of a compactification or verify the Hodge theorem for its boundary strata.
