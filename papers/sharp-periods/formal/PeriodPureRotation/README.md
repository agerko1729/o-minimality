# A criterion for integral polarization in weight one

[`SharpPeriods.PureRotation.verified`](../PeriodPureRotation.lean) treats
a full integral lattice, its intrinsic complex conjugation, and a filtration
of width one. Its rotation criterion needs three pieces of data.

1. The first step has half the complex dimension of the whole space.
2. A complex-linear endomorphism `T` preserves the lattice.
3. The first step lies in the sum of the eigenspaces for upper-half-plane
   roots of unity of a common positive order `m`.

The theorem proves equality with that eigenspace sum, `T^m = 1`,
opposition for the given conjugation, and existence of an integral polarization.
Repeated eigenvalues are allowed.

* [Riemann](Riemann.lean) constructs the polarized Hodge structure from
  the Riemann bilinear relations and identifies the opposed summands.
* [Average](Average.lean) sums a positive symmetric integral form over
  powers of `T` to obtain `Q`. The alternating form is
  `Q(x,Ty) − Q(Tx,y)`.
* [Spectrum](Spectrum.lean) proves orthogonality and positivity on the
  spectral summands. The entry point gives a coordinate test for the
  eigenspace condition and removes any need to assume periodicity on the
  entire space.

The initial positive symmetric form may be chosen using an integral basis.
The resulting polarization is integral and need not be principal.
