# Ordinary de Rham filtration of individual smooth fibers

The entry point is `SharpPeriods.PureFibers.verified` in [PeriodPureFibers.lean](../PeriodPureFibers.lean).

For a closed pair over a complex base, `flag p b x k` is defined by pulling the schemes back to the single complex point `x`, taking the ordinary Kähler filtration and integrating into the dual of the actual relative singular homology at `x`. The hypotheses allow smoothness to be imposed only on the given fiber of each member of the pair. The ambient fiber must be separated and quasi-compact. No input filtration, decomposition or complex comparison matrix is required.

* `Space` and `Fiber` prove that every affine presentation of the fiber computes the same filtration and that integration is a linear isomorphism. Strictness of the form differential is also independent of presentation.
* `Pull` proves preservation of the intrinsic filtration under compatible regular maps of covered pairs, including change of base.
* `Polarization` uses finite generation of integral relative homology to obtain the full lattice on actual fiber cohomology. Degree zero is always polarized of type (0,0).
* `Geometric` uses the integral local system and `MixedStrictness.starV` of the geometric pair. If the horizontal Čech cohomology of the form rows vanishes off the diagonal on one affine cover, every degree is strictly filtered, polarized and opposed on Betti cohomology.

The general result constructs a bounded canonical filtration. Positive-degree polarizability in this group requires the stated row-vanishing hypothesis. Arbitrary relative or open pairs can have mixed cohomology. The ordinary filtration on their Kähler complexes need not agree with the logarithmic filtration on a compactification.
