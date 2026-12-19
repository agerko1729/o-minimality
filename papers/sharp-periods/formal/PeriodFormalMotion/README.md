# Deformations and partial detection of singular periods

Import `PeriodFormalMotion` for the closed statements
`SharpPeriods.FormalMotion.verified` and
`SharpPeriods.FormalMotion.Detection.verified`.

## Deformations

`invariant` compares the endpoint actions of a family of ring
homomorphisms preserving the ideals and the incidence maps of a
finite algebraic covering. The parameter dependence is specified
by `Homotopy.Flow`. The proof chooses linear sections on the
generating charts and extends them to compatible polynomial lifts.
The completed cohomology groups therefore need no ambient smoothness
assumption on the given presentation.

`homogeneous` constructs cone pairs over any such base pair from
compatible equations of positive weighted degree. All variable weights
are positive. The equations may define singular or nonreduced schemes.
`Cone.equivalence` is the isomorphism on intrinsic cohomology induced
by the projection, `Cone.horizontal` gives its compatibility with
all base derivations, and `Cone.inverse` identifies its inverse for
any section. `Cylinder.invariant` compares arbitrary specializations
of algebraic homotopies in finitely many parameters.

## Testing a finite family of classes

Within `Detection`, the test maps are horizontal and their targets
have `Mixed.Origin`. On any finite-dimensional subsystem, `joint`
realizes their common kernel by a single test. The incoming images of
geometric origin span `generated`. The ambient space can be infinite.
`criterion` says that the subsystem has geometric origin exactly when
its intersection with the common kernel lies in this span.

`Model` starts with projective diagrams and complements. The closure
rules include quotients, subspaces, pairs and Mayer–Vietoris. Applied
to a square of pairs, `Model.descent` needs only injectivity on the
relative groups. `vanishing` and `images` use actual algebraic
morphisms to and from these models. The inclusion of the former in
the latter is invariant under deformation retractions and contraction
of cones.

`graphs` only requires the inclusion on the span of the given
independent sections. `pair_graphs` and `union_graphs` separate
the tests on the ambient parts from the boundary classes.
`partial_boundary` and `partial_overlap` allow testing just the
boundary classes needed in the given span. With `unrestricted`
these give definability in the analytic language on semialgebraic cuts.

These criteria do not establish that an arbitrary singular algebraic
family admits sufficiently many geometric pullbacks, or that a given
modification induces cohomological excision.
