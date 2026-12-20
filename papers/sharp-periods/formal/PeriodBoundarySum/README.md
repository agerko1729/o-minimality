# Joint quotients of mixed Tate systems

The closed certificate is `SharpPeriods.BoundarySum.verified : SharpPeriods.BoundarySum.Claims`. Consider finitely many relative cohomology systems on actual pairs over the same smooth base, with weights zero and two. Supply maps to the target cohomology that respect transport and the integral lattice. Their ranges together must generate the target. Every relation among the images must be supported on the lowest weight spaces of the sources.

* `Weights` shows that sums of images carry rational parallel weights with finite monodromy on the grades. It also proves algebraic generation of sums of Hodge steps.
* `Two` proves complementarity in the target. The lowest weight and total ranks are locally constant, so the complementary Hodge bundles have locally constant rank. Transversality follows from the two consecutive Hodge indices.
* `Theorem` constructs the integral graded polarizations and proves both admissibility tests. The freeness proof uses `BoundarySpan`. In the case of moving marked punctured lines the input involves only the lines, the geometric systems and the integral projection maps. It gives the precise fiber formulas for both filtrations.

For general source systems the input includes accepted filtrations, finite monodromy on the grades and the first test on all meromorphic discs. The second test follows from the Tate structure.
