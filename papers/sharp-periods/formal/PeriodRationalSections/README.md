`SharpPeriods.RationalSections.verified` proves generic algebraicity of holomorphic scalar functions with box-definable graphs on an affine étale chart. For a horizontal vector satisfying a linear differential system with regular coefficients on a smooth chart, it constructs a unique regular algebraic vector solving the same equations on the whole chart. The statement includes disconnected charts. It gives no effective degree bound.

- `Analytic` gives the germs of local inverse coordinates and proves that the fiber interpolation coefficients are holomorphic by Cramer's rule.
- `Definable` expresses the same coefficients as the unique solution of equations tested on all complex points of one fiber.
- `Generic` uses `RationalFunctions` to find polynomial denominators in the target coordinates. It proves differential simplicity of the polynomial ring by minimizing total degree.
- `Horizontal` computes the chart derivatives of regular functions. The ideal of common denominators is stable under each coordinate derivative for a horizontal vector, hence contains 1. Étale flatness, generic reducedness and the Jacobson property make complex point evaluation faithful.
- `Theorem` recovers the algebraic equations and uniqueness. The hypothesis on the graph refers to the affine presentation `AffineRings.Affine`. `algebraic_of_generic` can instead use a generic rationality certificate.
