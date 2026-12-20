# Admissibility for a dual marked period model

`SharpPeriods.PureDualBoundary.verified` proves both disc tests in every accepted regular realization of the companion. It returns the ordinary comparison, triviality of the deck transformation, vanishing of the normalized residue after ramification, stability of intersection ranks and admissibility for each realized interval.

`Limit` shows that limiting vectors satisfy the continued equations. A limiting weight-one vector annihilates every endpoint correction. If it also lies in the limiting first Hodge step, it therefore satisfies the equations at every sufficiently small nonzero disc parameter. This gives the reverse inequality to upper semicontinuity for the only possible jump in intersection rank.

The root file deals with the remaining extreme filtration steps and applies the rank criterion for boundary freeness. The zero residue gives the relative monodromy filtration. The hypotheses include a flat perfect pairing and the primitive correction of the marked generators. These hypotheses are checked for moving punctures on a fixed projective curve in `PeriodPureOpenVariation`.
