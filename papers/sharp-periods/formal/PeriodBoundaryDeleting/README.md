# Deleting wholly marked components in a family

`SharpPeriods.BoundaryDeleting.verified : Claims` reduces the
relative degree-one problem to a family on the surviving support
from [BoundarySupport](../PeriodBoundarySupport/README.md).

* `Immersion` constructs a **closed immersion** on the actual
  scheme pullback over the smooth base. It respects projections.
  The marking is exactly the inverse image, and points outside
  the marking have a unique preimage.
* `Theorem` applies
  [BoundaryExcision](../PeriodBoundaryExcision/README.md)
  to a homologically stable original pair. Given
  [BoundaryAtlas.Ready](../PeriodBoundaryAtlas/README.md)
  on the surviving family, it transfers the graded-polarizable
  variation and both disc conditions. `Computed` specifies the
  two filtrations via the inverse of the pullback on cohomology
  and the intrinsic filtrations on each surviving fiber.

The surviving family only needs to admit a mixed rational-curve
description on the base in question. Components contained in the
marking can have arbitrary dimension.
