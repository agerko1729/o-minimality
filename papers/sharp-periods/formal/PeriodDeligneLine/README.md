# Relative Gauss–Manin on marked punctured lines

`SharpPeriods.DeligneLine.verified` proves `Claims`. For the moving punctures and marks of `PeriodDeligneKummer`, `D M` is the two-node diagram of algebras whose arrow is evaluation on the ordered marks. Both algebras are smooth over the given complex base ring. Relative Kähler cohomology vanishes outside degree one. In degree one `frame M` and `basis M` are defined over the base itself.

With any algebraic differential coordinate frame on the base, `matrix` computes the Gauss–Manin operator on that basis. The negative noninitial indicators at the marks are horizontal. Differentiating the logarithmic class of the pole at $a_i$ gives a linear combination of those indicators, with coefficient
$\mathrm{d}\log ((b_{j+1}-a_i)/(b_0-a_i))$
at the $j$th one. The sign follows from the signed exterior operator on the marked row. The proof uses the closed absolute logarithmic differential, its restrictions to the marks and an absolute cochain witness for the connection. The submersion hypothesis of the operator is supplied by `Rings.smooth` using `sm`.

No shrinking of the base is required. The calculation gives the algebraic connection and its frame. It makes no assertion here about limits at collisions of points or about comparison of Hodge structures for higher-dimensional pairs.
