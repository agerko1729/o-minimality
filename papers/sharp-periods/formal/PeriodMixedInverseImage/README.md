# Inverse images of specified smooth mixed structures

`SharpPeriods.MixedInverseImage.verified : Claims` includes the
[transverse specialization certificate](../PeriodTransverseSpecialization/README.md).
The inverse image comparison applies to any morphism between smooth complex bases
with compatible transport of their specified stable relative Betti systems.
Neither flatness of the morphism nor triviality of the bundles is required.

* [Comparison](Comparison.lean) compares any two regular-singular
  realizations. `global` uses the constructed
  `GeometricGlobal.image` on both sides. A single unique isomorphism
  from the categorical inverse image respects the periods and connections.
  Every supplied graded-polarizable bifiltration gives a bifiltration
  on the target, including the quotient steps and Griffiths transversality.
* [Subbundle](Subbundle.lean), [Categorical](Categorical.lean) and
  [Strict](Strict.lean) construct actual subbundles of the algebraic
  target. For two given flags their Betti fibers correspond if and only
  if each step is the categorical inverse image, by a unique isomorphism
  commuting with the inclusions. This uses local retractions and
  evaluation at complex points to enforce the subbundle condition on
  the entire scheme.
* [Grade](Grade.lean) and [Polarization](Polarization.lean) transfer
  the summands, conjugations and polarizations on the weight quotients,
  including their local constancy on flat sections. This transfer is
  unique for the given comparison and prescribed source data. Rational
  structures and integral scaling are preserved when the comparison
  respects the rational or integral lattice, respectively.
* [Integral](Integral.lean) and [BaseChange](BaseChange.lean)
  prove integral compatibility for the canonical map of actual fibers
  of a pulled-back pair. `canonical` uses a pulled-back family satisfying
  the same finiteness and stability requirements as the original.
  It makes no claim that formation of a nonproper derived direct
  image commutes with arbitrary base change.
* On each affine window representing a smooth effective principal
  divisor, `Nearby` identifies the supported grade at 1 with the
  actual target sections, with all its weight and Hodge subbundles.
  The Hodge index on the target is one higher than the index on the
  graph. `divisor` converts an arbitrary such smooth quotient of the
  ring of an affine open into the required window.

Existence of the unfiltered geometric realization and of the
specialization filtration is proved independently. Mixed Hodge data on
the original realization are supplied. No choice of them is inferred
from the unfiltered local system.
