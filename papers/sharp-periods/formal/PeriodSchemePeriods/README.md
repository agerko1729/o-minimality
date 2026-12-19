# Intrinsic periods on scheme pairs

`SharpPeriods.Schemes.scheme_periods_verified` collects the
pairing, base-change, continuation and sharp definability results.

Take a complex scheme `X` over an affine complex base and a
closed immersion `Y → X`. The base algebra is nonzero and
of finite type. Use a finite cover with affine finite-type
intersections on `X` and `Y`. `PeriodSchemes` constructs
such covers for separated finite-type families. The fibers
and the closed subschemes may be singular or nonreduced.

For the chosen diagram `A` of affine intersections,
`A.Cohomology p k` is the cohomology of the relative
completed algebraic de Rham complex in a polynomial
embedding, with the signed Čech and relative differentials.
`PeriodHomotopy` compares polynomial embeddings. The
Betti input is ordinary complex relative homology of the
complex points of the *scheme-theoretic* fiber. The
functional `A.period` is uniquely characterized by actual
integrals on all tame representatives. It is independent
of the representative in each complex.

A `CoverMap` is a morphism of pairs over a morphism of
bases that respects the labeled covering opens. The
contravariant semilinear map on the intrinsic classes is
adjoint to the covariant regular map on Betti classes.
`Pulled.cover` constructs the inverse-image cover under
a morphism of affine bases. `Pulled.period` uses the
canonical isomorphism of scheme fibers. It does not
require an isomorphism on de Rham cohomology of the total
families.

`Parameterized` permits real parameter incidence with
quantified semialgebraic tests and uses slots that come
from complex points. `Regions.continued_iff` identifies
the transport requirement with endpoint agreement in
relative homology over each actual path, equivalent
to transport in any product trivialization along that
path. `Regions.initial` allows monodromy of the class
if the continued scalar is path-independent.

`Parameterized.estimate` has a budget from the equations
and representatives, independent of the Betti class and
the branch relation. `Schemes.sharp` gives the sharp
filtration for these generators with the format of
Theorem 1.1 and unscaled branch degree. `Schemes.included`
also gives first-order definability, with real parameters,
from the graphs of semialgebraic integrals and their
absolute convergence loci.

These results use a specified finite intersection diagram
and the Hartshorne–de Rham complex over the base.
They do not identify that complex with every
mixed-Hodge-module realization or establish a variation
of Hodge structure on a singular family.
