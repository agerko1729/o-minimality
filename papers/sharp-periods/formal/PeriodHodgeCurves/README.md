# Testing projective coordinates on complex lines

[The closed statement](Theorem.lean) is `HodgeCurves.verified`.
It uses étale coordinates on a smooth affine chart. Over a dense
principal open, the [étale table](../PeriodRationalEtale/README.md)
interpolates the values of a function on the finitely many sheets.
This reduces the algebraicity test for a holomorphic projective
field to a boundary condition in one complex variable.

1. For each ratio of coordinates, take the scalar coefficients in
   the interpolation basis. Restrict them to each complex affine
   line meeting the principal open. Test [meromorphic extension](Boundary.lean)
   at the missing points and at infinity. In the interior
   meromorphicity already follows from holomorphy of the field.
2. [On the projective line](Line.lean), this is equivalent to
   a polynomial identity with a nonzero denominator. Separate
   rationality and local division yield [regular projective
   coordinates](Projective.lean). A [finite cover](Cover.lean)
   recovers the definable graphs of all the ratios.
3. [After ramification](Sheets.lean) the test is equivalent to
   meromorphicity on the individual sheets. It only requires
   invertibility of the interpolation matrix off the center.
   [Descent under the power map](Power.lean) removes the
   ramification from the scalar criterion.

The [test on meromorphic arcs](../PeriodHodgeArcs/README.md)
constructs these lifts and dispenses with interpolation in the
statement for Hodge flags.
