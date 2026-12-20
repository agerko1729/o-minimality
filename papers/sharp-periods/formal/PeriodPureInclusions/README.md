# Relative labels over a smooth base

`SharpPeriods.PureInclusions.verified.relative` treats a stable relative pair whose absolute family satisfies `PureUnordered.Ready`. The marking must be finite on all fibers. In degree one it can have at most one point. The resulting admissibility holds over the original smooth base, without passing to strata. The `flat` comparison comes from the actual inclusion of the empty boundary, and the Hodge and weight flags are those of any smooth compactification.

`graphs` starts with two lists of maps to a smooth integral projective curve from a smooth quasi-compact base. They must be jointly distinct on each complex fiber. It removes the first union of graphs and uses the actual scheme pullback of the second union as relative boundary. For any sizes of the lists it proves local topological products. It proves canonical admissibility in every degree other than one for any number of relative points. In degree one it proves admissibility for at most one relative point and any number of punctures. No compactification is needed as additional input.

`products` establishes the joint topological triviality for any presentation with the same incidences on complex points. It uses the isotopies for the combined list to identify the relative sets as well as the graph complements.
