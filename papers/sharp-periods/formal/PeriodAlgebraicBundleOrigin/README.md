# Algebraizing diagram classes in a regular realization

A class of the finite weighted diagram may be represented, generically, by a class of another diagram with smooth absolute terms. `Origin` records this replacement by a linear homology identification, its backward compatibility with transport, and equality of the two integration pairings. `smooth` takes the same diagram whenever its terms are already smooth.

`Bond` compares the cycles with the dual of an algebraic connection in a chart. Only horizontal sections are required to induce parallel families of cycles. `bond` constructs this identification from a geometric comparison. The chart coordinates may be pulled back by any algebra homomorphism. No algebraicity or definability of the fiberwise comparison map is assumed.

On a locus admitting a basis of relative cohomology, `Bond.iso` identifies local horizontal frames by the initial value theorem and differentiation under transport. Arithmeticity of Gauss–Manin and regular singularities of the given connection make the inverse transpose algebraic. `Bond.generic` gives simultaneous denominators for the coefficients of the transported class.

For a smooth parameter ring with differential coordinates, `Bond.extend` gives a unique regular section over the entire affine parameter space. Its assumptions are that every integral principal restriction of the class admits an `Origin` and that inclusion from the initial fiber surjects onto the homology over each path. The proof finds an integral principal open on every component, clears the resulting denominators, and uses the one-sided limits of the integration pairing to remove poles. This does not require the base to be integral or the nodes to be smooth over the base. `smooth_class` verifies the first hypothesis for relatively smooth terms.

The closed proposition `SharpPeriods.AlgebraicBundleOrigin.Claims` includes both the generic and entire affine conclusions. Its proof is `SharpPeriods.AlgebraicBundleOrigin.verified`.
