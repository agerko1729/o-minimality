# Semialgebraic singular cochains on open subspaces

`Cochains.active f U` retains the singular simplices contained in `U` whose images under the coordinate map `f` have semialgebraic parametrizations. The cochain complex takes a product over all nonnegative dimensions, with the ordinary signed face coboundary on complex coefficients.

* `Basic` gives the coboundary, restrictions and pullbacks.
* `Dual` uses extension of linear functionals to deduce cohomology comparison from chains representing all ordinary cycles and detecting their boundaries.
* `Comparison` uses the semialgebraic homology theorem in `PeriodStokes.Homology`. Every compact subset of a relatively open piece in a semialgebraic set fits inside a semialgebraic subset of that piece. This suffices for each finite chain and witness of bounding.
* `Homotopy` uses ordinary singular homology to construct a homotopy-invariant cohomology pullback, natural for restrictions. `Theorem` identifies this pullback with the cochain map when a map between subspaces preserves tame simplices.
* `Gluing` and `Mayer` identify the complex on the union with the relative cone of the difference on the intersection, up to cohomology isomorphism. Subdivision and its homotopy stay inside the tame family.
* `Product` gives cochain isomorphisms for disjoint open covers, including arbitrary index sets.

A continuous homotopy equivalence gives an isomorphism on cohomology. A direct pullback on tame cochains requires preservation of tame simplices. `Cochains.verified` gathers the comparison, naturality, and gluing results.
