# Coherent modules in projective coordinates

`SharpPeriods.Sheaves.verified : Claims` proves finiteness of all Čech cohomology classes over a Noetherian coefficient ring for normalized affine coordinate charts.

- `Extension` extends an individual section on an intersection after multiplication by a power of the homogeneous coordinate product. The proof also clears torsion when two sections agree after restriction.
- `Grading` uses locally finite generators to make finitely many homogeneous global sections. Their polynomial combinations give a graded presentation in the sense of `PeriodCoherent`.
- `Localize` identifies each localized degree-zero piece with the original affine module. The identifications commute with restrictions and induce a linear equivalence of Čech complexes.
- `Modules` uses ratios of homogeneous coordinates to act on the chart modules. `Space.Quotient` says the normalized coordinate functions generate the chart rings after inverting the indicated product. `Space.Modules` imposes the usual lifting and kernel conditions for localization.
- `Theorem` invokes graded projective finiteness and yields `Space.Modules.finite`. The chart modules need only be finite over their own rings. The proof chooses the global homogeneous presentation.

The index set consists of nonempty subsets of the ordered homogeneous coordinates. The conclusion concerns the quotient of Čech cocycles by coboundaries for this cover. It includes rings with zero divisors. No comparison to topological cohomology is used.
