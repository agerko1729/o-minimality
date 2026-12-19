# Mayer–Vietoris for closed algebraic pairs

Import `PeriodFormalUnion` for `SharpPeriods.FormalUnion.verified`.
The binary geometric-origin result `Support.origin` is also available
from `PeriodFormalUnion.Theorem`.

A `Support A` specifies an ideal in each ring of the underlying
affine covering, compatible with restriction. The diagrams may be
singular. The union uses the intersection of the two ideals, and
the intersection uses their sum. The rings are of finite type over
a field containing the complex numbers.

* `Completion.square` proves exactness for any finite module
  over a Noetherian ring. Artin–Rees compares the two ideal
  filtrations on the left. Sums of compatible increments give
  surjectivity onto the completed intersection.
* `Support.mayer_vietoris` gives the three kernel–image
  equalities in the long exact sequence of intrinsic completed
  cohomology. `Support.injective` gives its initial injection.
  `Support.canonical_map` identifies the restriction maps.
* `Square.Morphism.natural` and `Support.horizontal` give
  naturality and commutation of the connecting map with every
  derivation of the base field over the complex numbers.
* `Support.origin`, `Support.origin_parts` and
  `Support.origin_inter` pass geometric origin through each
  position of the sequence. `Support.degree_zero` requires no
  intersection hypothesis.

No transversality or reducedness is required. The geometric-origin
statements use the specified origin results for neighboring modules
in the sequence.
