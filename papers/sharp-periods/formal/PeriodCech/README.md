# Relative periods on finite Čech covers

The entry point is `PeriodCech.lean`. The bundled theorems are
`SharpPeriods.Cech.comparison_verified`, `periods_verified` and
`verified`. The singular theory uses coefficients in ℂ.

## Comparison and transport

`shape m` uses the nonempty ordered intersections of the m charts.
Adjoining vertex zero marks the part in the relative subspace.
Deleting vertex zero has coefficient +1. The other deletions
change sign when zero is present. The vertical differential carries
the usual column sign. This gives the cone for the pair.

The pair may be any topological space and any subset, with a finite
relatively open cover. No acyclicity of the intersections or
closedness of the subset is required. `Cover.Atlas.equiv` compares
total homology with ordinary relative singular homology of the pair.
The linear map on total cycles is onto and its kernel is exactly the
total boundaries. `PeriodCycles` identifies the ordinary theory with
Mathlib relative singular homology. Subdivision works simultaneously
on a cycle and its bounding chain. The horizontal contraction can
use vertex zero for a singular simplex entirely in the relative part.

The nodes may be realized in independent spaces. A
`Family.Realization` identifies their incidence spaces with chart
intersections over the parameters in use. `Family.Realization.travels`
identifies both transport relations by applying the comparison to
the pair pulled back over an entire path. `Values.continuation`
preserves path independence of the scalar without imposing trivial
monodromy on the homology classes.

## Computing the pairing

`cocycle_iff` expresses the diagram equation by the usual alternating
deletions. A `Presentation` constructs a unique ordinary complex-linear
pairing whose value is the sum of the actual Bochner integrals on any
semialgebraic total cycle representing the class. Every ordinary class
has such a representative. The integrands use the pulled-back forms
and the independent barycentric coordinates of each simplex.

`Cohomologous.equal` and `LocallyCohomologous.realizes` prove
independence from a total coboundary. `Refinement.classes_project`
identifies the signed chain map of an arbitrary refinement with the
canonical isomorphism. `Change.weight_eq` computes its permutation
sign and gives zero for repeated vertices.
`Refinement.Compatible.same_periods` permits both refinement and an
additional total coboundary. The comparisons are tested on tangent
germs and allow singular loci.

## Affine coordinates and quantitative statements

The following constructors give a diagram geometry without a separate
hypothesis on cancellation, representatives, transport or period cost.
Here j counts iterations of the elementary bound in `Cycles.Size.height`.

| Initial data | Constructor | Output index |
| --- | --- | --- |
| Chart embeddings, pairwise transitions, relative parts | `Family.Charts.Bounds.geometry` | j + 6 |
| Euclidean charts with an open gluing relation | `Gluing.Input.geometry` | j + 8 |
| Compatible regular fractions on principal open sets | `RegularGluing.Bounded.geometry` | j + 13 |
| Complex fractions and constructible complex loci | `ComplexGluing.Bounded.geometry` | j + 14 |

Each constructor also has a `presentation` version taking the
bounded local forms and their cocycle identities. The last three
construct the underlying topological space and the pair. The fractions
determine the continuity and openness of the coordinate changes.
Realification at most doubles the polynomial degree.

`Given.definable` is unconditional over expansions defining
semialgebraic integrals. In particular the graphs are definable from
the smooth absolute periods of `PeriodSphere`. `periods` gives the
original format and unscaled degree for quantified branch data under
`IntegralBound (Counts.upper 252)` and the stated iteration budget.
`conclusion_small` gives a smaller format bound for any specified
integral rate. At this interface regularity and the closedness equations
are properties of the supplied local forms. Existence of representatives
of arbitrary scheme-theoretic de Rham classes is a separate question.
