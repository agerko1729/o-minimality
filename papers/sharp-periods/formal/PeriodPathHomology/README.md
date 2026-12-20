# Paths in ordinary relative singular homology

[Simplices](Simplices.lean) and [Cycle](Cycle.lean) place continuous
loops and paths between marked points in the singular chain complex
of the pair, over any commutative ring. [Functional](Functional.lean)
descends a relative path cocycle to homology. [Naturality](Naturality.lean)
identifies the resulting pullback with the original Betti pullback.

[Generate](Generate.lean) proves a generation test. If every closed
relative path period in any abelian group which vanishes on the
designated paths has a primitive zero at every marked point, then
those paths generate relative homology. The proof uses a quotient of
the actual chain module, so it also detects integral torsion.

The closed declaration is `SharpPeriods.PathHomology.verified`.
