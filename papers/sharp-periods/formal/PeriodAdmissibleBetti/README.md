# Relative monodromy at a geometric boundary

[Loop](Loop.lean) takes the original rational stalk of the derived
relative Betti image. It uses transport determined by restriction to
the endpoints of the pullback of the pair over a path. The operator
is the logarithm of the unipotent part per turn. `C2` denotes the
existence of its relative monodromy filtration for the specified
rational parallel weights. [Disc](Disc.lean) gives a necessary and
sufficient finite subspace test and the unique answer. The complex
answer is obtained by extending scalars at every step.

[Generator](Generator.lean) reduces the condition on the whole
punctured disc to the test on one turn at any base point. A loop of
nonzero winding tests the same condition. [Analytic](Analytic.lean)
includes every nonconstant holomorphic change of parameter fixing
zero, on sufficiently small discs. [Boundary](Boundary.lean) treats
a holomorphic germ in a locally finite-type complex scheme meeting
the smooth stratum arbitrarily near the puncture. Its lift is unique
and the criterion is independent of the radius.

[Pure](Pure.lean) proves the condition for a single nonzero weight
grade. In the general criterion the weight filtration is input and
the subspace inclusions still have to hold. The other condition on the
Hodge filtration in the logarithmic extension is separate.

The closed declaration is `SharpPeriods.AdmissibleBetti.verified`.
