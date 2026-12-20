# Specializing the structure sheaf along an arbitrary regular function

`SharpPeriods.SpecializationLaurent.verified` extends the [affine specialization results](../PeriodSpecializationOrigin/README.md) from polynomials in the base coordinates to the structure sheaf with **any** function $g$ in a smooth complex affine coordinate ring $R$. The base has an exact coframe, as on a standard smooth chart.

* `Derivation` uses the relative de Rham complex of the identity morphism to prove arithmetic holonomicity of the coordinate Weyl action on the structure sheaf. It extends derivations to $R[s,1/s]$.
* `Frame` adjoins the coordinate $t=s+g$. Its dual normal field is ordinary differentiation in $s$. The tangential fields are $\delta_i-\delta_i(g)\partial_s$.
* `Parts` maps principal parts of Laurent polynomials to $R[\partial_t]$. A pole of order $k+1$ gives $(-1)^k/k!$ times the basis vector $\partial_t^k$. The normalization makes the map commute with the differential operators.
* `Theorem` proves surjectivity, all operator identities and the arithmetic criterion and growth bound for the graph and its rational V-grades.

Here the affine differential modules are taken over the polynomial Weyl ring of the chosen coordinates. Multiplication by arbitrary elements of $R$ need not preserve these particular Weyl filtration steps. Passing to the intrinsic filtration over $R$ requires an additional construction.
