# The Hodge norm of a nilpotent chain

[SharpPeriods.SchmidNorm.bound](../PeriodSchmidNorm.lean) applies to a polarized horizontal grading on the upper half-plane whose Hodge metric satisfies

\[
H(z+1)=\exp(N)^* H(z)\exp(N).
\]

If \(N^{k+1}v=0\), then for each \(j\ge 0\) there is \(C\) such that

\[
\|N^jv\|_{H(iy)}^2 \le C\,y^{k-2j} \qquad (y\ge 1).
\]

Only the chain of \(v\) has to terminate. The theorem imposes no nilpotence condition on the other vectors. The certificate `SharpPeriods.SchmidNorm.verified` includes the estimate on the entire strip \(0\le x\le1,\ y\ge1\) for vectors \(\exp(-xN)N^jv\), and the subharmonicity used in the proof. This is an upper bound on the squared norm. It does not by itself construct a limiting filtration.

## Harmonic metric

[Metric](Metric.lean) identifies the self-adjoint operators \(A,B\) satisfying \(H_x=HA,\ H_y=HB\) and proves \(\Delta H=H(A^2+B^2)\). [Pairing](Pairing.lean) handles the real part of the Hermitian form. [Energy](Energy.lean) uses the disc estimate for the grading to bound the vertical logarithmic derivative of the squared length of a flat vector by a constant times \(1/y\).

## Comparison on a chain

[Calculus](Calculus.lean), [Transport](Transport.lean), [Equation](Equation.lean) and [Chain](Chain.lean) compute the derivatives after removing horizontal monodromy with \(U=\exp(-xN)\). The metric \(U^* H U\) is periodic.

[Weights](Weights.lean) uses \(c_0=1\) and \(c_i=c_{i-1}/(i(k+1-i))\) for \(1\le i\le k\). Put

\[
L=\sum_{i=0}^k c_i y^{2i-k}\|U N^iv\|_{H(z)}^2 .
\]

[Square](Square.lean) computes the adjoint of the shift along the chain for this weighted pairing. Its commutator cancels the second derivative of the logarithm of the weights. [Sum](Sum.lean) writes \(\Delta L\) as a sum of two squared norms. Cauchy–Schwarz gives \(|\nabla L|^2\le L\Delta L\), hence \(\log L\) is subharmonic when \(v\ne0\).

## Maximum on the cylinder

[Logarithm](Logarithm.lean) and [Cylinder](Cylinder.lean) subtract \(\delta(y+\log y)\) from \(\log L\). The new function has strictly positive Laplacian. Its vertical derivative is nonpositive above a finite height by the energy bound. It attains its maximum at height one because periodicity identifies the two vertical sides. Taking arbitrarily small positive \(\delta\) gives the same upper bound for \(\log L\). [Uniform](Uniform.lean) bounds each nonnegative summand and recovers the stated power of \(y\).
