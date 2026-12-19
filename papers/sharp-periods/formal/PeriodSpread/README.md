# From smooth charts to arithmetic nilpotence

`SharpPeriods.Spread.verified : Claims` supplies commuting derivatives on the geometric base, arithmetic nilpotence of de Rham subquotients and the principal-open graph theorem. It removes the ring-of-definition, lift, transition coframe, curvature and prime-divisibility hypotheses from the explicit cochain construction.

- `Base` includes any finite set of algebraic functions in a finitely generated differential ring. A finite separability test on a basis ensures that residual derivations are determined by the ordinary coordinates.
- `Coordinates` and `Diagram` spread out a polynomial chart, its Jacobian inverse, all transitions and any chosen cocycle. Alternation makes the coefficient support finite.
- `Lifts` differentiates polynomial coefficients via dual numbers, solves the implicit derivative equations using the inverse Jacobian and descends the derivations to the quotient rings.
- `Transition` proves that algebraic restriction maps induce closed pullbacks and that the pullbacks compose. It allows logarithmic coordinates when boundary functions pull back to monomials in boundary coordinates times units and are nonzero divisors.
- `Theorem` constructs the absolute differential, relative cohomology and connecting map on a finite algebraic diagram. The resulting connection and every differential subquotient satisfy the arithmetic criterion when fixed-degree Čech cohomology is finite.

## Scope

`Family` uses explicit affine complete intersections. It records the algebraic restriction maps and their composition law. `Family.Coherent` asks for finite generation in each fixed form degree for all sufficiently large supporting rings. The filter `large` means that a single finite set of field elements must be included. The field is a finite extension of a complex rational function field. No hypothesis refers to singularity growth, monodromy or the behavior at a prime. The criterion does not supply identification of the algebraic subquotient with a particular topological period system.
