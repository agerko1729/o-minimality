# The function field of an implicit chart

`SharpPeriods.Point.verified : Claims` constructs the finite field of the chart, its parameter derivatives and admissibility of transported graphs for several intrinsic classes of rational equations.

- `Component` uses the identity principle in implicit coordinate discs. The vanishing ideal of a connected complex chart is prime. A disconnected chart can instead be given a prime containing the implicit equations whose relations vanish on the whole chart.
- `Field` and `Quotient` construct the fraction field of the coordinate ring. The local inverse ensures that the parameter functions are algebraically independent. The invertible Jacobian kills relative derivations. Kähler differentials then vanish, and the field is finite over the parameter field.
- `Calculus` constructs the unique commuting extensions of ordinary differentiation by a lift to the dual numbers.
- `Matrix` reflects identities from analytic points to the generic field and proves equivalence of analytic and algebraic flatness.
- `Reduction` accepts absolute lifts of independent relative cocycles with prescribed differential reductions modulo relative coboundaries. It proves that these are equivalent to a horizontal basis of a subspace of cohomology. Such reductions exist for every basis of the full connecting module.
- `Theorem` constructs a nonempty principal-open regular rational equation for every differential subquotient of a projective connecting module. A supplied equation already regular on the entire chart gives definability on arbitrary semialgebraic branch restrictions in that chart.

## Applying the criterion

For a connected implicit patch use `T := connected A h`. A rational system `P : Equation A r` with `P.Reduces T` gives `General.Admissible A P.localMatrix` from semialgebraicity of the patch alone. Alternatively use `P.Arithmetic T` or `P.Projective T` for its standard-frame connection. None requires the user to choose a field extension, generic point or extension of a parameter derivation.

The graph result applies to the horizontal germ and pairing hypotheses of `PeriodGeneral`. The existence of a generically regular equation makes no claim about extension of that particular frame through its own poles.
