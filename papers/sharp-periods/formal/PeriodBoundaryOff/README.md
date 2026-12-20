# Admissibility from rationality off the relative marking

`SharpPeriods.BoundaryOff.verified : Claims` gives a common finite
smooth affine frontier stratification for any finite list of
finite-type complex affine families of closed pairs pulled back to
a common finite-type base. It needs the rational function field
test on complex fibers **in the image of the specified parameter
map**. The test only applies to components meeting the complement
of the marking. Components contained entirely in the marking may be
arbitrary. The other components must have function field
isomorphic to the rational function field in one variable.

`Ready` supplies a graded-polarizable variation and both disc
conditions on the actual degree-one relative singular cohomology of
each pulled-back family. `Explained` identifies its two filtrations
by the transfer through the closed immersion of the surviving
components. The explicit normalization calculations are those of
[BoundaryDeleting](../PeriodBoundaryDeleting/README.md) and
[BoundaryAtlas](../PeriodBoundaryAtlas/README.md).

The proof first constrains a semilinear specialization to come
from the parameter family. It then uses
[BoundarySupport](../PeriodBoundarySupport/README.md)
over each integral site of the base. The generic-open constructions
are combined with the algebraic stratification for homological
stability of the entire original pair. Pointwise integral
excision transfers the filtrations and admissibility.
`many` allows unrelated families, an arbitrary closed subset of the
base, and auxiliary selectable conditions on the strata.

For absolute cohomology include the unit ideal among the markings.
That choice requires rationality on every component.
