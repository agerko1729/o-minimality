# Intrinsic cohomology of a principal subcover

Import `PeriodSubcover`. All results are in
`SharpPeriods.Subcover`.

* `principal` proves that an injective choice of charts induces an
  isomorphism on embedding-independent classes, provided the
  retained charts give a principal cover on each omitted
  intersection. The coefficient algebras have finite type over
  a complex base algebra. They may be singular.
* `verified` identifies this isomorphism with the map preserving
  the ordinary relative period pairing.
* `relative_comparison` and `local_model` compare acyclicity of
  supported subquotients in arbitrary smooth ambient
  presentations of the same singular diagram.
* `singular_corner` constructs the smooth principal presentation
  needed for a single omitted intersection. The principal
  generators need cover only the closed subscheme given by
  the ideal.
* `via_corners` reduces intrinsic invariance to these independent
  local comparisons.

## Proof

Replacing the ideals on an upper set of vertices by the unit
ideal kills the corresponding completed modules. This gives a
surjective map of graded complexes. Its kernel is acyclic
exactly when restriction induces isomorphisms in all degrees.
Naturality of smooth comparison makes this condition
independent of the smooth presentation. Applying the argument
to the difference between two upper sets isolates a corner.

Choose a polynomial presentation of the corner's coordinate
algebra. Lift the principal generators, localize at their
products, and use the inverse image of the ideal. This gives
surjections with exact inverse images of the ideals on the
whole corner. In the smooth diagram, completed affine vanishing
from `PeriodLeray` gives acyclicity. Applying the local
comparison and then the finite filtration by omitted vertices
proves the result for the initial diagram.

No compatible smooth ambient localization diagram for the
whole cover is assumed. The local smooth presentations can be
chosen independently.
