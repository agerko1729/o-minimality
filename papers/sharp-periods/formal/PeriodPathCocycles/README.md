# Path cocycles and logarithmic periods

A function on continuous paths with values in an abelian group is
closed if it vanishes on the alternating boundary of each singular
triangle. [Square](Square.lean) and [Contract](Contract.lean) prove
the homotopy formula and produce primitives on contractible spaces.
[Union](Union.lean) proves the gluing rule on open sets without any
continuity hypothesis on the function on paths.

[Logarithm](Logarithm.lean) and [Period](Period.lean) construct the
cocycle of a nonvanishing complex function. A continuous logarithm
exists along the interval and on a triangle. Its endpoint difference
is independent of the logarithm and has integral winding on loops.

The closed declaration is `SharpPeriods.PathCocycles.verified`.
