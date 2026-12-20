# The curve test from arithmeticity

`SharpPeriods.IntegralTraits.rational` proves `AlgebraicBundle.Rational F` from `WeylKatz.Bundle.Global F` on a smooth complex scheme. `origin` gives the result for the specified geometric origins. `factor` transfers rationality and definability of frames to a regular-singular connection whose local solutions are a subquotient of those of F. `verified` includes the curve test directly for commuting coordinate equations over an affine complex algebra with a common integral model.

* `Presentation` realizes the valuation ring of an algebraic curve in its fraction field. It uses the residue at the place, a smooth affine neighborhood with the chosen uniformizer as differential coordinate, and the unit Jacobian of its presentation to spread the Euler derivation.
* `Lattice` applies the cyclic equation argument of `PeriodKatz` and the splitting theorem for rational residues. It produces scalar Fuchs relations of length at most the rank and then a full logarithmic lattice.
* `Theorem` uses the chain rule for the pullback of the flat system. The integral model from `PeriodIntegralModels` lies in the actual chart ring and can be specialized by an algebra map to a curve field with nonzero kernel. The chosen place need not have a center in the chart. The conclusions therefore include exceptional curves and points at infinity.

The rational-exponent assertion uses algebraic curve places. The transfer of monodromy for more general holomorphic discs under an isomorphism of solution sheaves is a separate result in `PeriodRationalTransport`.
