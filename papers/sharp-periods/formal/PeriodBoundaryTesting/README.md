# Testing the two boundary conditions on algebraic arcs

`SharpPeriods.BoundaryTesting.verified` applies to a regular realization of relative cohomology with specified graded-polarizable mixed flags. Both boundary conditions on every meromorphic disc are equivalent to both conditions on all unipotent algebraic arcs in affine bundle charts of any one regular realization with these flags.

Freeness follows from approximation preserving filtered ranks and central fibers. For rational monodromy a free homotopy on a sufficiently small disc preserves the test by transport of the stalk and its weight filtration. The arc used for this homotopy need not be one of the arcs used for the approximation. Polynomial expansion proves that ramification preserves algebraicity of an arc, so it suffices to use arcs with unipotent monodromy.

`FiniteOn` compares intersection dimensions for finitely many Hodge and weight indices and applies the rational linear monodromy test at one positive turn. In a weight grade of shift `a i` and depth `n i` the Hodge indices are bounded. `slots` uses the explicit symmetric interval of radius `1 + ∑ i, (|a i| + n i)`, including the zero and full steps. `deck` verifies the unipotence hypothesis from the analytic deck matrix. A normalized lattice exists for each unipotent algebraic arc.

The number of linear tests per arc is finite. The quantifier over algebraic arcs remains unrestricted.
