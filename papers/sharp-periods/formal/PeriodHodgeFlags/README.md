# Hodge flags on a geometric period stratum

[Theorem.lean](Theorem.lean) proves `SharpPeriods.HodgeFlags.verified`.
The subspaces in this theorem may vary under parallel transport.

* A field of complex Betti subspaces corresponds to an algebraic
  subbundle if and only if it satisfies [Step](Criterion.lean).
  In a local algebraic frame for the de Rham bundle, take the
  maximal minors of any basis of the subspace. These projective
  coordinates must have local holomorphic lifts and their ratios
  must have definable graphs on the algebraic chart. Both conditions
  are [independent of the basis](Frame.lean).
* [Algebraization of the minors](../PeriodHodgeCoordinates/README.md),
  followed by [normalization](Normalization.lean), gives generators
  and a retraction on [principal opens](Bundle.lean). They recover
  the subspace everywhere. Conversely, [algebraic frames](Frames.lean)
  give the required coordinates.
* For nested steps, [analytic Griffiths transversality](Probe.lean)
  tests derivatives of arbitrary local holomorphic sections in
  a horizontal frame. It is [equivalent](Transverse.lean) to lowering
  of the algebraic filtration by the connection. Hence a decreasing
  Hodge flag with these properties gives a filtration compatible
  with the [order of every differential operator](Operators.lean).

The criteria are [independent of the regular realization](Transfer.lean).
The theorem does not assert the existence or definability of
a canonical Hodge flag for every algebraic pair.
