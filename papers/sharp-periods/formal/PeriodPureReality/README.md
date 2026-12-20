# No nonzero holomorphic one-form class has real periods

`SharpPeriods.PureReality.verified` proves that in degree one the canonical Hodge step $F^1$ has zero intersection with its conjugate for the integral Betti lattice. The scheme and its closed subspace are smooth over a point. The hypotheses include separatedness, quasi-compactness, and compactness of the analytic complex points. `PeriodPureCompact` supplies analytic compactness for closed projective embeddings and standard projective presentations.

The proof first handles any compact Čech atlas with smooth affine rings in level zero. It makes no dimension assumption. If the class of a pure form-degree one cocycle is fixed by Betti conjugation, then the **cocycle itself** vanishes.

- `Cochains` represents a conjugation-fixed class by a real singular cocycle. Comparison with integration gives a cochain whose coboundary agrees with the imaginary part of the integrated form.
- `Nodes` reads this cochain on points. Its coboundary measures endpoint differences within charts and alternating differences across intersections.
- `Overlap` uses the two opposite Čech signs to glue the imaginary parts of the point values to a single real function.
- `Compact` applies `PeriodPurePeriods` and the maximum principle componentwise. This forces the algebraic one-form to vanish. The real and imaginary parts of a class in the intersection with the conjugate are both fixed by conjugation.
- The entry module identifies this conjugation with the one from integral cycles on the actual scheme pair, using the canonical comparison of `PeriodDeligneCech`.

The theorem proves disjointness. Full opposition in degree one also requires a dimension or spanning argument. A polarization requires further information about the lattice.
