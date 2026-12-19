# Betti transport and scalar monodromy

Import `PeriodBetti`. The namespace is
`SharpPeriods.Variation.Paths`.

## Along a path

* `travels` proves unique transport along a path of
  scheme points covered by local products of pairs.
  `moving` is the linear equivalence between homology at
  any two times. `segment` proves compatibility with
  transport along any subpath. `compose` and `reverse`
  handle path composition and reversal.
* `of_smooth` constructs a coordinate neighborhood at any
  smooth point of a finite-type affine base with a local
  product of pairs. `Regular` only asks for these data at
  the points of the path.
* For a basis of relative cohomology, `Along` is the
  condition that the vector along the path comes locally
  from analytic solutions of the intrinsic dual
  Gauss–Manin equations. `corresponds` identifies it with
  evaluation on the moving Betti class for every initial
  period vector. The vector may have monodromy.
* `verified` proves existence and uniqueness of both
  continuations, agreement of the functionals on every
  cohomology class at every time, and equivalence of
  bijectivity of comparison at the endpoints.
* `conjugate` constructs commuting linear isomorphisms
  on the Betti and dual sides of the comparison map.
  `comparison_iff` propagates injectivity and surjectivity
  separately. `travels_iff` uses injectivity at one point
  to characterize transport by horizontal continuation.
  `arbitrary` uses surjectivity at one point to admit any
  initial dual vector.

To prove uniqueness of transport, paste the projections
of local products over consecutive subintervals, adjusting
by a constant homeomorphism at each join. The resulting
map of the entire pullback to the initial fiber restricts
to an isomorphism of pairs on every fiber. Consequently
all fiber inclusions induce injections on homology.
Existence follows by lifting locally and propagating the
equality of the two included classes. This argument uses
continuous paths and does not require the path to be
semialgebraic.

## Scalar periods

`Scalar.initial_iff` compares the intrinsic continued
period with horizontal continuation of a genuine initial
period vector at one point of each labeled parameter
component. Only the designated scalar must be independent
of continuation. `Scalar.estimate` gives its sharp graph
charge and definability in any structure containing the
semialgebraic integral graphs. `Scalar.arbitrary` admits
an arbitrary initial vector under surjectivity of
comparison at a single point of each component.

The proof does not derive a basis, a local product or a
one-fiber comparison isomorphism for general families.
The transport and graph estimates for actual initial
cycles do not require injectivity or surjectivity.
