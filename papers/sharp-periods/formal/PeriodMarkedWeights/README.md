# Monodromy weights of the marked-line variation

The grouped target is [`SharpPeriods.MarkedWeights.verified`](Theorem.lean). The middle weight step is the span of the integral classes from the marked points. Every graph obtained by a logarithmic correction of the forms complements this step, and its coefficients are unique. The uncorrected step is the span of the logarithmic classes.

[Operator.lean](Operator.lean) computes the monodromy logarithm from actual singular cohomology transport. It is the difference from the identity and its square is zero. [Relative.lean](Relative.lean) identifies the relative monodromy filtration, centered at 0 and 2, with the weight filtration indexed by the integers. A nonzero period matrix rules out an equivariant splitting on every finite power cover.
