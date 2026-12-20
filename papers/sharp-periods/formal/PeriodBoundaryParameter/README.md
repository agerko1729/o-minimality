# Rationality of the geometric generic fiber

[Theorem.lean](Theorem.lean) gives `SharpPeriods.BoundaryParameter.verified : Claims`. Over an arbitrary algebraically closed field, an affine integral finite-type ring with rational function field has a finite birational normalization by a punctured affine line. This algebraic result applies to the reduction of the geometric generic fiber of a complex affine family. If the marking does not contain that entire fiber, there are algebraic data of the form used by [BoundaryAffine](../PeriodBoundaryAffine/README.md). This includes the unit ideal, giving absolute cohomology.

[Coordinate.lean](Coordinate.lean) generalizes the polynomial proof in [DeligneRationalExistence](../PeriodDeligneRationalExistence/README.md) to a variable ground field. [Conductor.lean](Conductor.lean) uses integrality of the inverse factors at all punctures to prove finiteness. [Marking.lean](Marking.lean) constructs a nonunit conductor element divisible by an element of the marking ideal and splits its zero set. Unit and equality tests on this set supply the collision and marking data.

The conclusion here is over the indicated field. Obtaining uniform data over an open subset of the original base requires a separate spreading argument.
