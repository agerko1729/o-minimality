# Winding about a finite set of poles

[Theorem](Theorem.lean) proves that a closed period on the punctured
complex line with values in any abelian group admits a global
primitive exactly when it vanishes around each pole. One positively
oriented separating circle per pole suffices. [Values](Values.lean)
computes the logarithmic periods of these circles.

For an isolated pole use two star-convex slit charts. Their overlap
has two sides. [Bridge](Bridge.lean) shows that the difference of the
local primitives agrees on both sides when the circle period is zero.
[Gap](Gap.lean) separates two poles by a strip containing none of the
poles. [Primitive](Primitive.lean) inducts on the number of poles
inside an open convex region.

The closed declaration is `SharpPeriods.PuncturePeriods.verified`.
