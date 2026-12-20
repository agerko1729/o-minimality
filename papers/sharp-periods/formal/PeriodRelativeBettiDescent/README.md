# Integral descent for compatible product charts

`SharpPeriods.RelativeBetti.Descent.verified : Claims` proves that the actual inclusion of any fiber into a pullback induces integral relative singular homology isomorphisms in every degree. The parameter space must be contractible and the pulled-back pair must have the finite product atlas of [PeriodRelativeBettiGeometric](../PeriodRelativeBettiGeometric/README.md). Once the atlas is given, the proof is purely topological.

The proof identifies homology equivalences of subspace inclusions with acyclicity of integral relative chains. Subdivision, a prism and filling on pairwise overlaps prove descent along finite open covers. Each chart contracts in its base coordinate. The chart homotopy works on every overlap and on the relative locus, even when the coordinate changes vary with the base. The two resulting absolute comparisons induce the relative one by Mathlib's short exact sequence of chain complexes.

The result concerns the ordinary singular chain complexes of both spaces, with no restriction to semialgebraic or piecewise smooth cycles.
