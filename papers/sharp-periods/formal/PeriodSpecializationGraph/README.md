# Rational specialization along a polynomial

`SharpPeriods.SpecializationGraph.verified` proves that the graph of every polynomial applied to an arithmetic holonomic Weyl module again has both properties. In characteristic zero over an uncountable algebraically closed field, it has a unique [rational Kashiwara–Malgrange filtration](../PeriodSpecializationCanonical/README.md). Differential module maps give strict maps of graph filtrations. The equation may have singular zero locus or vanish identically.

* `Polynomial` bounds growth after adjoining a polynomial variable or a delta distribution at zero.
* `Graph` uses a polynomial shear of the delta extension. It proves the explicit formulas on $M[\partial_t]$. The actions are $t=p-\partial/\partial(\partial_t)$, multiplication by $\partial_t$, the original positions, and $\partial_i-(\partial_i p)\partial_t$.
* `Theorem` identifies the graph map on coefficients and applies the strictness theorem.

Here `AlgebraicBundleNode.Regular` means holonomicity and the arithmetic Frobenius criterion. The certificate concerns the algebraic differential module. In particular it does not compare topological and differential nearby cycles.
