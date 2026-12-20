# Testing mixed boundary behavior on the original disc

The closed target is `SharpPeriods.BoundaryExtension.verified : SharpPeriods.BoundaryExtension.Claims`. Fix a regular realization of the relative Betti system and accepted Hodge and weight flags. The statement also specializes to `PerverseMorphisms.Flags`.

* `Window` allows either \([a,a+1)\) or \((a,a+1]\) for rational \(a\). Every window supplies a unique local logarithmic chart in the chosen fundamental solution. The actual Hodge and weight steps always extend individually as holomorphic subbundles by `BoundaryMixed.disc_result`.
* `on_disc` says that on one arc C1 is equivalent to constancy at zero of all Hodge–weight intersection dimensions on all left-closed shifted extensions on the original disc. Degree one means \(z\mapsto z^1\). If C1 holds, all windows on the original disc and on every power cover have a joint adapted holomorphic basis. On any unipotent cover a single window containing zero suffices.
* `every` and `both` quantify over all meromorphic discs. Then one fixed window containing zero, such as \([0,1)\) or \((-1,0]\), suffices. `Result.finite` gives the same universal condition using `BoundaryTesting.FiniteTest` on unipotent algebraic arcs of any regular realization of the same specified flags. The freeness and relative monodromy checks are finite on each such arc. There can be infinitely many arcs.

These results compare interval conventions and tests for the specified smooth mixed data. They impose no unconditional freeness claim on arbitrary mixed extensions.
