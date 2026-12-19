# Smooth pairs in compatible projective coordinates

`SharpPeriods.SmoothProj.Pair.common_exists` takes a finite family
of graded coordinate algebras with the same named slots. It chooses
one list of homogeneous polynomials whose principal opens cover
each member and are standard smooth there. A basic chart may be empty
on some members. It suffices that the original basic charts on each
member be smooth. `Common.ofSchemes` derives this condition from
degree-one generators and smoothness of the original scheme morphisms.

* [Products](Products.lean) and [Choice](Choice.lean) choose the
  common opens. This uses the unit ideal on the ambient polynomial
  chart. An element in the kernel of a quotient gives the empty
  principal open there. Products refine good opens, so even an
  entire component in a kernel is allowed.
* [ChartMaps](ChartMaps.lean), [Graded](Graded.lean) and
  [Scheme](Scheme.lean) prove the agreement of coordinate pullbacks
  with Mathlib's contravariant maps of projective schemes. The
  inverse image of each intersection is the same intersection on
  the other member. Arbitrary rings with zero divisors are allowed.
* [Family](Family.lean) constructs compatible diagrams from
  coordinate-preserving algebra maps. For a two-term diagram this
  gives the relative complex of the pair. [Intrinsic](Intrinsic.lean)
  identifies the connection on ordinary Kähler forms with the canonical
  connecting operator and proves mixed geometric origin.
  On an algebraic patch, `Common.principal` constructs a regular
  equation on a nonempty principal open. `Common.unrestricted`
  accepts a specified equation and a reduction of ordinary relative
  cocycles at the generic point and gives the graph theorem throughout
  the original patch.

The origin assertion concerns the constructed differential module.
A family given by a general mixed Hodge module still needs a
comparison with this system.
