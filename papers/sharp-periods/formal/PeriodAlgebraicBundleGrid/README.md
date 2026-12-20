# Arithmetic descent and cohomological comparison

`SharpPeriods.AlgebraicBundleGrid.verified` proves the two assertions in `Claims` for finite filtrations. A `Layers` object presents a complex as a finite list of rows whose differential is triangular. Each diagonal differential can be rescaled by a prescribed nonzero complex number.

* `Descent.lean` proves that successive quotients of the filtration on cohomology are subquotients of row cohomology. The proof works with a linear relation whose two projections describe the graded class and its representatives in the row. Lifting supported cycles shows the relation respects the base coordinates and the Gauss–Manin operators. Weyl holonomicity and the integral center criterion then pass through the filtration.
* `Assembly.lean` proves comparison by applying the same filtration to the mapping cone. It also constructs the Gauss–Manin family of a finite filtered complex. `arrows` verifies the required compatibility when the incidence maps commute with projection, scalar action and exterior multiplication, and adjacent rows have opposite signs.

The hypotheses concern the individual rows and the incidence maps. No degeneration of a spectral sequence or splitting of the filtration on cohomology is required.
