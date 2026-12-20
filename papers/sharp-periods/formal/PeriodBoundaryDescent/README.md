# Smooth descent of filtrations

The closed certificate is `SharpPeriods.BoundaryDescent.verified : SharpPeriods.BoundaryDescent.Claims`.

Let \(f:X\to Y\) be a smooth surjection of smooth complex bases. A compatible identification of the relative cycles identifies the complex period bundles over \(X\). A step on \(X\) is `Constant` if the subspace it defines at a point of \(Y\) is independent of the lift. An algebraic step descends uniquely if and only if this holds. No rationality of that step is needed.

* `Functions` proves descent of regular functions constant on complex fibers. Smoothness makes the affine fiber product reduced. Specialization gives equality on that tensor product. The faithfully flat equalizer then represents the common value uniquely over the base. Open images and principal restrictions give the local version.
* `Generators` uses the same nonvanishing minor to normalize all the generators. The normalized minors agree on the fibers because the underlying subspaces agree. They descend to regular functions and give a local direct summand of the downstairs bundle.
* `Steps` verifies that these generators represent the actual Betti subspaces by applying the horizontal algebraic comparison to a basis of sections.
* `Transverse` lifts arbitrary vector fields by formal smoothness over the dual numbers. The horizontal comparison then proves Griffiths transversality downstairs.
* `Flags` treats rationality, flatness and compatibility of the resulting steps. `Theorem` gives the closed criterion for an entire bifiltration. Once a graded polarization of the descended data is specified, it also gives equivalences for C1 and C2 and for their conjunction.

This group works for positive-dimensional smooth fibers. It descends the flags and does not assume in the construction of the steps that a polarization has already descended. Fiberwise independence refers to the actual comparison on relative cohomology. Arbitrary flags on the same unfiltered local system need not satisfy it.
