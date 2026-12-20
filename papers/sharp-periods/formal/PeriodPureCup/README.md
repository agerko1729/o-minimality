# Singular cup products of period classes

The theorem `SharpPeriods.PureCup.verified` constructs and characterizes the degree-one cup product on the actual complex Betti spaces of a topological space paired with the empty subspace. No finiteness assumption is needed for the product or its integrality. Where integral homology is finitely generated, the conjugation agrees with that defined by the full Betti lattice.

* `Singular` characterizes singular cochains representing a class by evaluation on every cycle. Those representing zero in positive degree are exactly the coboundaries.
* `Product` evaluates the Alexander–Whitney cochain on the first and last edge of a triangle. Calculations on triangles and tetrahedra prove the cocycle identity, the coboundary formula for the symmetric part and compatibility with changing representatives.
* `Pairing` descends the product to a skew-symmetric bilinear map and characterizes its vanishing by exactness.
* `Conjugation` compares coefficientwise conjugation with its action on periods.
* `Integral` lifts integral singular cocycles, represents every integral homology class by an integral chain after coefficient change, and identifies the classes of integer-valued cocycles with the Betti lattice. The product preserves this lattice.

The result does not require a fundamental class or assert Poincaré duality.
