# Logarithmic comparison on a complementary open

Import `PeriodLogComparison` for `SharpPeriods.LogComparison.verified`
and its bundled statement `Claims`.

Start with a finite `Spread.Family` of smooth charts. The marked
parameters give the local normal crossings divisor. Pullbacks
preserve the boundary in the monomial sense. The only additional
local assumption `Regular` says the marked parameters are
non-zero-divisors. It follows from the two-way boundary
compatibility of a projective atlas, including each component
of a finite projective diagram.

* `affine` gives an ordinary smooth presentation of a principal
  localization. Adjoining one variable for the reciprocal gives
  one new equation. The determinant is multiplied by the
  inverted element, and the old relations together with the new
  equation generate the full kernel.
* `openFamily` constructs the affine rings on the complement
  by inverting the product of marked parameters. `open_map`
  identifies each extended pullback. `Open` also accepts an
  isomorphic choice of localizations.
* `descend` and `Chart.reduce` remove poles of any finite
  order. Contraction with the logarithmic coordinate field and
  division by the pole order give a correction by an exact form.
  The proof applies whenever the differential of the input has
  logarithmic coefficients.
* `Natural.Local.reduce` passes through the columns of the
  finite incidence diagram. `Natural.Scalar.bijective` and
  `Natural.Horizontal.rule` give the comparison on cohomology
  and its compatibility with the connecting map.
* `Open.deRham` and `Open.deRham_rule` identify the logarithmic
  connecting module with the ordinary algebraic de Rham module
  on the open. `projective` proves geometric origin there.
  `open_graph` gives analytic-language graphs on unrestricted
  semialgebraic cuts of the base for independent systems of
  algebraic classes on this open.

The input supplies the normal crossings presentation. The results
do not construct such compactifications for arbitrary varieties or
compare all singular pairs with smooth diagrams.
