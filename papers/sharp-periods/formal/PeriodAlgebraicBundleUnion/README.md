# Hartshorne comparison for closed unions

`SharpPeriods.AlgebraicBundleUnion.verified` proves `Claims`. In a smooth affine complex ambient scheme, integration from the ideal-adically completed algebraic de Rham complex is an isomorphism on cohomology of the singular closed support, if it is a finite union of closed pieces with smooth reduced intersections. The ambient complex and the forms may be chosen in any smooth affine embedding. The more general inductive criterion `Pieces` allows further decompositions of the intersections.

The theorem uses the ordinary comparison with tame singular cochains from `PeriodCochains`. `Absolute.computes` evaluates the comparison on an arbitrary tame simplex with any order-one lift of the form. `Absolute.natural` proves functoriality for algebra maps preserving support.

- `mayer` proves the closed-cover analogue of Mayer–Vietoris on tame cochains. A simultaneous triangulation gives open neighborhoods of the two pieces and their overlap. Each inclusion is a homotopy equivalence.
- `Formal.mayer` proves Mayer–Vietoris for completed relative forms over a ring. `Formal.thick` gives nilpotent invariance and `Formal.smooth` gives formal-to-ordinary comparison for smooth quotients.
- `assemble` converts finite covers into instances of the inductive criterion. `Absolute.comparison` proves the comparison through compatible Mayer–Vietoris squares.

This root proves the absolute comparison, with no requirement that the pieces meet transversely. It does not assert such a decomposition for every singular variety.
