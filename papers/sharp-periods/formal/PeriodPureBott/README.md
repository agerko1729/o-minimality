# Untwisted Hodge cohomology of projective space

For N homogeneous coordinates and 0 ≤ n < N, the Čech complex of Kähler n-forms on the standard ratio charts has a one-dimensional cohomology group in Čech degree n. All its other cohomology groups vanish. The certificate in `SharpPeriods.PureBott.verified` exhibits a non-boundary class supported in degree n. Every closed cochain equals a unique scalar multiple of this class modulo boundaries. This is the untwisted case of the projective space calculation.

[Diagram](Diagram.lean) defines the linear incidence differential and the generator certificate. [Connecting](Connecting.lean) proves that an exact sequence of diagrams with acyclic middle term carries such a generator to the next degree via the connecting map.

[Middle](Middle.lean) computes the middle term of the exterior Euler sequence coefficient by coefficient in the ordered wedge basis. [Constants](Constants.lean) identifies the initial class given by the constant 1. [Classes](Classes.lean) iterates the connecting construction with the local logarithmic section. The resulting representatives can depend on the choice of pivots. The dimension and vanishing results are independent of this choice.
