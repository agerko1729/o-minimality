# Algebraizing all the places in the curve test

[`SharpPeriods.SpecializationTraits.verified : Claims`](Theorem.lean)
proves that the algebraic maps into the fraction field used by
[`CurveTest.Test`](../PeriodCurveTest/Trait.lean) all come from smooth
punctured affine curves. The source algebra of the map must be of finite
type. The curve may have poles in its map to the original affine chart,
or its image may lie in a proper closed subset.

* [Normalization](Normalization.lean) proves the local parameter is
  transcendental. The integral closure of the polynomial parameter
  ring is a finite Dedekind domain with the given fraction field.
* [Center](Center.lean) identifies the original DVR with the local
  ring at its center on this normalization.
* [Etale](Etale.lean) and [Chart](Chart.lean) use the uniformizer,
  separability of residue fields and flatness over the line to produce
  a principal neighborhood étale over the line.
* [Shrink](Shrink.lean) permits including any finite list of regular
  germs as functions on a smaller affine neighborhood.
* [Realize](Realize.lean) clears the poles of the images of finitely
  many generators. Inverting just the parameter on the smaller curve
  gives a factorization of the entire map.

The argument works over an algebraically closed field of characteristic
zero. Over the complex numbers, filtered specialization of the algebraic
pullback at the puncture implies the rational residue criterion. The
extension of the filtered module is a separate hypothesis in this root.
No compactification of the original affine chart is required.
