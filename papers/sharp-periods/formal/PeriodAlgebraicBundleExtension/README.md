# Removing poles by limits along coordinate axes

Import `PeriodAlgebraicBundleExtension`. The statements are in
`SharpPeriods.AlgebraicBundleExtension`. The closed proposition `Claims`
and proof `verified` give the main theorem `extend`.

On the complex points of a smooth affine scheme with an étale coordinate
frame, suppose that a scalar function is generically regular on every
component. At every point and along each coordinate axis, suppose that
the function tends to its value at that point along some sequence of
nonzero coordinate displacements tending to zero. Then the function is
the evaluation of a unique element of the coordinate ring.

The hypothesis `DenseRegular` tests the ideal of all denominators against
every nonzero ring element. The lemma `localized` produces denominators
from a regular function on a principal open. The theorem `principal`
uses the finite reduced generic fiber to obtain a single nonzero
polynomial denominator. The proof of `remove` successively divides out
its irreducible factors. Their inverse images are reduced by étaleness.
The extremal case in which a function could be supported on a proper
coordinate hypersurface is ruled out by `cancel`. The axial limits
make its support ideal stable under every coordinate derivative.
