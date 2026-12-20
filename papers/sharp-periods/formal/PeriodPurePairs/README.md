# The compact contribution to relative cohomology of moving open curves

`SharpPeriods.PurePairs.verified` uses disjoint lists of ordered moving punctures and relative points in a fixed smooth integral projective curve over a smooth quasi-compact base. It applies to the open graph complement, including the explicit scheme in `PeriodPureInclusions`.

The actual inclusion of the open pair into the compact pair defines a flat pullback on degree-one singular cohomology. The `Comparison` module computes its action after identifying the compact fiber with the fixed projective curve. The map preserves the mixed structures and its range is exactly weight at most one. The Hodge and weight filtrations on the range are the strict images of the compact filtrations. The proof gives preservation of this range under arbitrary path transport.

For at most one puncture the map is onto. Thus the full relative cohomology in degree one is a variation and is admissible in the interval [0, 1]. Any number of relative points is allowed, without further stratification. For at most one relative point and any number of punctures the other comparison in `PeriodPureInclusions` gives admissibility in [1, 2]. When both lists have more than one point, the compact comparison controls the weights through one. This argument leaves the extension by weight two untreated.
