# Algebraization of morphisms of solution sheaves

`SharpPeriods.RationalMorphism.verified` gives full faithfulness for flat algebraic bundles with definable frames on a smooth complex scheme. The solution spaces here are duals, so a map of horizontal solution sheaves from F to G gives a unique morphism from the algebraic sheaf of G to that of F. It intertwines their flat connections on every affine open. `regular_iso` takes a rational connection, a regular-singular one and an isomorphism of their solution sheaves and recovers a unique algebraic isomorphism in the reverse direction.

* `Inverse` and `Horizontal` compute the intertwining differential equation from the analytic equations for local fundamental solutions of the two bundles.
* `Frame` trivializes a pulled-back solution sheaf along a contraction by lifting the homotopy. `Definable` works on the faces of a semialgebraic triangulation. The linear equations determining the intertwiner use graphs of horizontal solutions and their images. The resulting definability and differential equations give algebraic matrix entries by `PeriodRationalSections`.
* `Gluing` and `Sections` separate sections by complex evaluations, glue the local pullbacks by the sheaf axiom, and prove compatibility with the connection in all directions.
* `Equivalence` and `Theorem` construct the dual action of a bundle morphism, establish the bijection on morphisms and recover isomorphisms.

Frames need only be definable piecewise on semialgebraic parameter sets. The solution map need not be given by algebraic or definable functions in the hypotheses. There is no requirement that the smooth base be irreducible or admit a single global frame.
