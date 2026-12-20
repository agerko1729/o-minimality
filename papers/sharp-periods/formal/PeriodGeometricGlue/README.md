# Arithmetic realization from local comparisons

`SharpPeriods.GeometricGlue.verified` constructs a finite locally free algebraic connection on the entire smooth complex base of a `GeometricPeriods.Pair`. Its analytic solutions identify with the transported relative cycles. The image has any prescribed cohomological shift, and the connection satisfies `WeylKatz.Bundle.Global`.

The input `Local P` asks for an open algebraic neighborhood at every scheme point, an arithmetic bundle on that neighborhood, and a `Link` identifying its dual fibers with the given cycles and taking local flat families to horizontal sections. These choices can have different affine presentations. Their agreement on overlaps is a conclusion.

1. [Regions](Regions.lean) restricts both presentations to the same affine base. [Transitions](Transitions.lean) uses uniqueness of local solutions and the algebraicity theorem for horizontal maps to compare their coefficients.
2. [Coordinates](Coordinates.lean) separates regular functions by their complex values. [Sheaf](Sheaf.lean) glues fields of linear functionals on the cycle spaces. [Trivializations](Trivializations.lean) gives actual finite free trivializations on the localized sites.
3. [Probes](Probes.lean) represents every vector field at any complex point by a tangent to an analytic probe. [Pairings](Pairings.lean) computes derivatives in a local frame. [Differentiation](Differentiation.lean) uses all flat cycles to prove the derivative is independent of the frame. [Connection](Connection.lean) proves the Leibniz, bracket and restriction identities.
4. [Arithmetic](Arithmetic.lean) recovers the original free model in each window. [Transport](Transport.lean) constructs the global dual comparison, and [Theorem](Theorem.lean) packages the shifted image.

The construction works on the whole base without requiring an irreducibility or quasi-compactness hypothesis. The numerical bounds for specific period integrals are separate from this qualitative descent theorem.
