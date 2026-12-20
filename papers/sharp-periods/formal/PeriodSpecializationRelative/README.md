# Rational graph specialization of a coherent algebraic connection

`SharpPeriods.SpecializationRelative.verified` includes the arithmetic specialization results through `SpecializationLaurent.Claims`. On a smooth affine chart over ℂ with an exact coframe, it constructs the rational Kashiwara–Malgrange filtration for the graph of any regular function and any connection on a finitely generated module. It works over the whole coordinate ring. The jumps lie on a discrete rational grid, and the shifted Euler operator has a uniform nilpotence exponent at each grade. The proof uses the left-module convention with operator ∂ₜt − α on the grade at α.

- `Module` and `Unique` define the intrinsic graph module M[∂ₜ], normal and tangential operators, and generation over regular scalar functions and differential operators of V-order zero. Spectral elimination and cofinality prove equality of any two filtrations satisfying these axioms.
- `Scalar` takes the span over all regular functions of the filtration constructed over the coordinate Weyl algebra. The Leibniz rule proves stability under every regular vector field.
- `Tensor` and `Compare` express the filtration on M[∂ₜ] as the image of the scalar filtration tensored with M. Every module map preserves the steps. A surjection takes both sides of each jump onto their counterparts.
- `Division` and `Flags` prove bijective multiplication by t at positive indices, also after intersection with decreasing coefficient flags satisfying the stated cancellation condition. The zero submodule and kernels of maps to projective modules satisfy cancellation over reduced rings. The proof accounts for the components on which the function vanishes identically.

This constructs an algebraic filtration. It does not construct a mixed Hodge structure or identify the graded pieces with topological nearby cycles.
