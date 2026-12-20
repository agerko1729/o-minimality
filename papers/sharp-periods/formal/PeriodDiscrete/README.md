# Comparison in dimension zero

`Discrete.evaluation` identifies the coordinate ring of an affine sheet with empty differential frame with all complex-valued functions on its finite set of points. The Kähler differential module vanishes, so the algebra is étale over the algebraically closed ground field.

Every continuous simplex in this finite discrete space is constant. `Discrete.exact` uses the alternating face signs to characterize zero cohomology classes by their degree-zero values. `Discrete.comparison` then proves that any cochain map with the stipulated evaluation of zero-forms is an isomorphism on cohomology. The closed statement is `Discrete.verified`.
