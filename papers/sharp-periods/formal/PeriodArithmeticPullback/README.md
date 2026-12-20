# Comparing local systems on a dense open

`SharpPeriods.ArithmeticPullback.verified` takes a dense open immersion of smooth complex schemes, a globally nilpotent algebraic bundle on the source and a regular-singular algebraic bundle on the target. A pointwise isomorphism on the complex duals that preserves local continuation along every continuous path on the source suffices. The target bundle is then globally nilpotent and has rational exponents and definable frames everywhere.

* `BaseChange` proves the chain rule and preservation of arithmeticity, regular singularity and rational exponents under algebra maps of smooth affine bases with specified coframes. These maps need not be dominant.
* `Points` and `Solutions` identify both directions of continuation for the affine presentation of a pulled back bundle. The equations are verified on intrinsic holomorphic probes.
* `Comparison` gives the path criterion `Identifies`. A comparison of Betti cohomology germs by `GermIso`, together with two de Rham comparisons, gives this criterion.
* `Open` refines the source and target algebraic charts along an open immersion. On the image each regular target chart admits an arithmetic realization. `Theorem` combines this with the generic-point test.

This proves transfer even when the comparison is available only on a dense open. It assumes that the target already has a regular-singular algebraic realization.
