# Detecting a closed one-form through integration

`SharpPeriods.PurePeriods.verified` concerns a smooth affine algebra over $\mathbb C$ and an algebraic closed one-form $\eta$. Suppose a real function $u$ on the complex points has endpoint differences given by the imaginary parts of the actual integrals of $\eta$ on tame edges. Then $u$ is continuous and satisfies the local maximum principle. If $u$ is locally constant, $\eta=0$ as an algebraic differential form.

No continuity of the input function is required. `Paths` uses the comparison between ordinary and tame chains on open sets to replace a continuous path by a tame chain with the same boundary. `Scalar` proves the endpoint formula by the cochain Stokes theorem. `Local` identifies the potential up to a constant with the imaginary part of a holomorphic primitive. `Framed` uses reducedness and the complex points to detect each algebraic coefficient. The entry module applies the framed theorem on a cover by standard smooth principal opens and uses localization of Kähler differentials to descend vanishing.

The final detection statement tests **every tame edge**, including edges whose endpoints differ. A separate global argument is necessary when only periods on cycles are real.
