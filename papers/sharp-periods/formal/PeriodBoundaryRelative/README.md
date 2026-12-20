# Intrinsic filtrations with arbitrary affine markings

`SharpPeriods.BoundaryRelative.verified : Claims` proves functoriality
of the relative degree-one mixed Tate structures under all
regular maps of pairs. It also proves existence and preservation
of both filtrations through a closed embedding covering the
unmarked locus, provided the source has the intrinsic structure.

* `Probes` extends
  [BoundaryCanonical](../PeriodBoundaryCanonical/README.md)
  by allowing infinite relative subsets. Each auxiliary enlargement
  adds only finitely many points. This agrees with the original
  definition for finite markings. The two subspaces are functorial
  even before testing that they are complementary.
* `Theorem` treats a closed embedding through its surjection on
  affine algebras. Every line probe either lands entirely inside
  the marking or factors algebraically through the embedding.
  In the first case it vanishes on relative cohomology.
  Applying integral excision after every finite enlargement proves
  exact agreement of the two intrinsic filtrations.

`Ready` records integral fullness, rationality of the bottom
weight, and complementarity. The mixed structure and its
polarizable diagonal grades are constructed from these data.
