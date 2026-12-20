# Testing the logarithm with the original transport

For a characteristic-zero filtered vector space with transport `T`, take
any positive `e` with `(T^e-1)^n=0`. [Theorem](Theorem.lean) gives
the finite [kernel lift test](../PeriodAdmissibleWeights/README.md) on
`T^e-1` for the relative filtration of `log(T^e)/e`, including its
formula and invariance under `T`.

[Perturb](Perturb.lean) shows that changing the degree −2 symbol by a
nonzero scalar and adding terms of lower degree preserves both graded
isomorphism conditions. Apply this first to the logarithm and then to
the inverse exponential. [Lefschetz](Lefschetz.lean) also handles
positive ramification and reversal of orientation.
[Maps](Maps.lean) compares the normalized logarithms under additive
maps between different coefficient fields.

The closed declaration is `SharpPeriods.AdmissibleOperator.verified`.
