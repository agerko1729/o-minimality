# Limits of relative Kähler integrals on coordinate lines

Import `PeriodAlgebraicBundleTruncation`. The statements are in
`SharpPeriods.AlgebraicBundleTruncation`. The closed proposition `Claims`
and proof `verified` give the main theorem `limit`.

A finite diagram has affine degreewise rings over a parameter algebra
equipped with a differential coordinate frame. Its absolute differential
forms project onto its relative forms. For any absolute lift of a relative
cocycle, the fiber pairings of a parallel family of cycles tend to their
initial value on a compact straight segment in the coordinates. The
hypotheses on the segment ask that tame cochains suffice over its pieces
and that the initial fiber surject onto its total homology. They require
neither a uniform bound on the representatives of the cycles nor smoothness
of the diagram terms.

`Portions` applies dominated convergence to polynomial approximations
of a step function. `Levels` verifies the required absence of atoms.
On a tame simplex, equality at a fixed time persists locally almost
everywhere on the level set. Consequently the horizontal factor of the
differential of the lift vanishes there. `Weights` shows that multiplying
this differential by any algebraic parameter function gives a closed
singular cochain on the segment. A second horizontal factor pairs to zero
because the base derivatives are proportional on this locus. The root
constructs the actual truncated cocycles by taking limits on each simplex
and applies `AlgebraicBundleLimits.continuity`.
