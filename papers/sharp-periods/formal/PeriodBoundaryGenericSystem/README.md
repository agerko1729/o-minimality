# Generic construction of admissible Deligne variations

`SharpPeriods.BoundaryGenericSystem.verified : SharpPeriods.BoundaryGenericSystem.Claims` applies to an affine family morphism of complex schemes, a closed marking and a morphism to its base from an integral affine scheme of finite type.

`Model` gives a test on the geometric generic algebra of any Cartesian affine model. Its Krull dimension must be at most one. Each minimal prime meeting the unmarked locus must give a rational function field in one variable or a point. The test is independent of the model. If all the minimal primes satisfy this condition, the dimension bound follows and the marking is arbitrary.

One denominator then suffices for smoothness of the restricted base, stability of the original Betti family, and admissible graded-polarizable mixed variations in all degrees, with pointwise agreement of both Deligne filtrations on the actual original scheme fibers. The same conclusion holds over each smaller nonempty principal open obtained by multiplying the denominator. Higher cohomology vanishes. The reverse implication of `iff_result` uses the geometric condition on the complex fibers included explicitly in `Result`.

`Theorem` also treats an existing accepted system. If a dominant integral affine family maps to its smooth base, identifies the Betti data and matches both flags on a principal open, the geometric generic test implies both disc conditions on the entire smooth base. The dominant map need not be finite.
