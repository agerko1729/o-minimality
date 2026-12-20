# The intrinsic module sheaf and its algebraic connection

`SharpPeriods.AlgebraicBundleSheaf.source` is a sheaf of modules on the actual scheme. Its sections on all Zariski opens are canonically linearly isomorphic to the completed relative cohomology sections of `LocalPeriods.LocalClass.modules`. This change of universe makes the sheaf an object of Mathlib's ordinary category of scheme modules. It retains all the original sections, including classes with zero periods.

There is a unique algebraic connection computing the completed Čech Gauss–Manin operator on every smaller affine site. Over a smooth homologically stable stratum the period comparison to any regular realization of the Betti direct image is a unique morphism of left algebraic D-modules. For a relatively smooth pair this morphism is an isomorphism of left D-modules on the whole stratum.

- [Source](Source.lean) proves smallness of the stalks and sections using cofinal affine neighborhoods. It realizes the original sheaf as a scheme module, with explicit compatibility of restriction.
- [Restriction](Restriction.lean) prolongs vector fields to arbitrary affine sites. Étale uniqueness, base change and independence of the cover give equality of the derivatives of any two representatives of the same germ.
- [Germs](Germs.lean) proves the Leibniz rule, flatness and restriction compatibility, and constructs the intrinsic connection.
- [Comparison](Comparison.lean) identifies regular-function evaluations, proves linearity on all opens and derives horizontality and D-linearity from the calculation on each affine chart. Relative smoothness gives a two-sided D-linear inverse.
- [The main statements](../PeriodAlgebraicBundleSheaf.lean) include uniqueness, commutativity under comparison of regular realizations, and `verified : Claims`.

This connection exists even without a smooth base or a coherence hypothesis on the source. The conclusion about the full algebraic D-action uses smoothness of the base. The intrinsic scheme construction requires a separated morphism of finite type and a closed relative part.
