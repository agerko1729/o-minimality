# From limits on a line to sections on an affine chart

Import `PeriodAlgebraicBundleApproach`. The closed proposition
`SharpPeriods.AlgebraicBundleApproach.Claims` and its proof
`verified` give the criterion `extend`.

A period of any relative diagram class is written in a frame on the
dual of fiber homology. The hypothesis `Behaves` asks that initial
cycles admit local parallel continuations whose frame coordinates
are continuous at the initial point. The other inputs are surjectivity
on homology over pulled-back paths and generic regularity of the
coefficients on each component. The output is a unique vector over
the base coordinate ring that evaluates to the given period on every
cycle at every complex point.

`Segments` constructs arbitrarily small compact linear segments in
the étale coordinates and proves tame comparison on the inverse
images of their pieces. The deformation of an initial basis stays
nonsingular near the initial point. Solving the resulting finite
linear system along a segment gives the axial limits needed for
algebraic pole removal.
