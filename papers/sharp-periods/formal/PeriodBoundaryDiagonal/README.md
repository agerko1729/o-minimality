# Hodge–Tate specialization and empty weight grades

`SharpPeriods.BoundaryDiagonal.verified : SharpPeriods.BoundaryDiagonal.Claims` applies to an accepted smooth system for a geometric pair. The test uses its actual Hodge and weight filtrations indexed by all integers. Odd weight grades must vanish, and the Hodge filtration on each grade of weight \(n\) must vanish above \(n/2\). Purity gives the other half of the Hodge–Tate condition. The chosen indexing of the finite filtration may include empty odd grades.

* `Monodromy` proves that each loop satisfying `RelativeBetti.Monodromy.Conclusion` has a relative monodromy filtration. Over both the rationals and the complex numbers this filtration equals the original weight filtration. Graded polarizations give unitary actions on the nonzero grades. The unipotent power therefore acts trivially there. Empty odd grades ensure the resulting logarithm lowers weights by two.
* `Theorem` treats meromorphic discs in arbitrary unipotent logarithmic charts. Passing both disc tests is equivalent to existence of the unique limiting mixed Hodge structure and to the one-step Hodge filtration on each limiting weight grade. The limit uses the actual Betti lattice, has the original weights and satisfies `DeligneTate.graded`.

In this class C2 is automatic. C1 still requires the specialized intersections of Hodge and weight steps to have the expected dimensions.
