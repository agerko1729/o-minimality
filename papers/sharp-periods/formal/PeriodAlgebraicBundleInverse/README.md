# Inverse image of comparable algebraic connections

Import `PeriodAlgebraicBundleInverse`. The public statements are in
`SharpPeriods.AlgebraicBundleInverse`. The closed proposition `Claims` and
proof `verified` collect the two isomorphism theorems.

* `inverse` takes a morphism of smooth complex schemes, vector bundles
  with integrable connections and an identification of the horizontal duals
  along the morphism. The source connection passes the curve test with
  rational exponents. The target connection is regular singular. There is
  a unique isomorphism from the categorical pullback of the target bundle
  to the source bundle which realizes the fiber identifications and
  intertwines differentiation.
* `geometric` gives this isomorphism for compatible Betti realizations.
  The characterization `Agrees` tests **all** regular sections on **all**
  opens and **all** Betti classes on each fiber. `Parallel` is the pullback
  connection formula in every compatible pair of étale frames. It tests
  every derivation on the source algebra and contracts the target
  derivatives against the derivatives of the pulled-back coordinates.
  The morphism need not be dominant.

`Universal` proves that any morphism to the direct image sending local
bases to local bases satisfies the pullback universal property. It uses
sheaf gluing with arbitrary modules as the receiving objects.
`Coordinates` shows that a change of basis extends across a ring map,
including the restriction maps of the structure sheaf.
`Charts` identifies a single algebraic change of basis for every
transposed section on a pair of affine charts. The root compares the
actual algebraic derivations with the operators on free scheme modules.

The isomorphism uses Mathlib’s `Scheme.Modules.pullback` and
`pullbackPushforwardAdjunction`. Its uniqueness is relative to the specified
identification of the local systems. In particular this does not assert
that a connection on a bundle has a trivial automorphism group.
