# Specialization grades and the ramified central fiber

`SharpPeriods.BoundaryEigen.verified : SharpPeriods.BoundaryEigen.Claims` is the closed target. Use the full meromorphic \(V\)-filtration in [PeriodBoundaryV](../PeriodBoundaryV/README.md).

* `Characters` takes the grade at \(\alpha=1+j/e\) to the fiber at zero of the nilpotent lattice on a degree \(e\) cover. It uses \(v\mapsto t^{-j}v(t^e)\). The reverse map uses the corresponding character projection and descent to a meromorphic germ. Their composite on the grade is the identity. Summing the opposite composites over \(0<\alpha\le1\) reconstructs the covered central fiber.
* `Fiber` identifies the nilpotent endomorphism of the grade with the covered Euler residue divided by \(e\). Both maps respect every subspace of the original meromorphic space, with its induced filtrations. A gauge gives an isomorphism from the covered lattice modulo the parameter to its central coordinate space. The identification respects subspace limits and the logarithmic operator.
* `Theorem` proves that freeness of the double grades after a unipotent cover is equivalent to commutation of the Hodge–weight intersection with specialization in \(0<\alpha\le1\). The same compatibility then holds on all grades.

Explicitly, let \(I_\alpha(L)\) be the image of \(V^\alpha\cap L\) in \(V^\alpha/V^{>\alpha}\). The test is \(I_\alpha(F^p\cap W_i)=I_\alpha(F^p)\cap I_\alpha(W_i)\).
