# The finite diagram of a relative hypercover

In `SharpPeriods.Hyperdescent.Pair`, `shape N` has two columns of `N` terms. They describe the ambient space and the marked space. The arrows are simplicial faces within each column and the morphism from the marked terms to the ambient terms. The signs and the degree shift on the marked side are those of the homological cone.

[Cancel.lean](Cancel.lean) proves cancellation of weighted composites, and [Sweep.lean](Sweep.lean) computes each column of the horizontal differential. In [Diagram.lean](Diagram.lean), `Ladder.scheme` takes the complex points of the given schemes, and `Ladder.scheme_cancel` proves the diagram identity for the resulting continuous maps. [PeriodRelativeBettiResolve](../PeriodRelativeBettiResolve/README.md) proves that the resulting diagram computes relative homology in the specified range.
