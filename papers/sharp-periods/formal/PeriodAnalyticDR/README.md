# Analytic de Rham comparison

[Complex](Complex.lean) constructs the analytic de Rham complex of a smooth algebraic flat bundle. The forms are alternating differential forms in local coordinates. [Primitive](Primitive.lean) gives local exactness in positive degree and [Zero](Zero.lean) identifies the degree-zero kernel.

[Resolution](Resolution.lean) compares the shifted complex with the shifted local system, recovers the comparison on stalks and describes the algebraic sections. The closed statement is [`AnalyticDR.verified`](../PeriodAnalyticDR.lean).
