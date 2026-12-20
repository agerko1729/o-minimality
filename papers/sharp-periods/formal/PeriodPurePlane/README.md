# Smooth projective plane curves

`SharpPeriods.PurePlane.verified` applies to every nonzero homogeneous equation of positive degree in three complex variables. It constructs the ordinary graded quotient of the polynomial ring by the principal ideal, takes its scheme Proj, and proves properness. For each smooth such scheme it proves the integral Hodge theorem in all degrees, including strictness and the signed cup polarization in degree one. The genus satisfies `2g = (deg F−1)(deg F−2)`. The same conclusions apply to isomorphic fibers and to other standard graded presentations of the coordinate algebra.

* `Homogeneous`, `Leading` and `Reciprocal` turn a form with value one at the last axis into two monic equations.
* `Ratios`, `Parameters`, `Equivalence`, `Affine`, `Overlap`, `Charts` and `Cover` identify the homogeneous localization rings, their transition maps, and the two opens covering the scheme.
* `Direction` and `Normalize` find an exterior point and change the linear generators of the same graded algebra. No restriction on the original coordinates is needed.
* `Grading` and `Equation` construct the graded quotient and the scheme. A dilation into a polynomial algebra separates the homogeneous components.

The calculation of the coherent rows is in `PureMonic`. The analytic input concerning holomorphic primitives, cup products and positivity is in `PurePolar` and its dependencies. The proof for plane curves uses no Betti rank hypothesis.
