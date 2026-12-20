# Proper étale maps on complex points

[Theorem.lean](Theorem.lean) gives `SharpPeriods.BoundaryCover.verified : Claims`. An étale scheme map over a smooth complex scheme induces a local homeomorphism on complex points. If the scheme map is proper, its map on complex points is a covering with finite fibers. Empty fibers are allowed. There is no global separation or quasi-compactness hypothesis on the base.

[Points.lean](Points.lean) proves local invertibility in affine differential coordinates. [Trace.lean](Trace.lean) treats compact separated sources, then proves local constancy of a trace in an arbitrary additive commutative monoid. Local constancy at each point of the specified fiber suffices. [Theorem.lean](Theorem.lean) uses base change over affine opens to remove the global assumptions on the source. This supplies the topological part of the trace construction for graded polarizations.
