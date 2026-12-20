# Integral Noetherianity for differential operators

`SharpPeriods.SpecializationOperators.verified : Claims` works
over a Noetherian commutative coefficient ring and a finite set
of linear operators whose pairwise commutators are scalars.

* `finite` proves every stable submodule of a finitely generated
  differential module is finitely generated under the operators.
  Adjoin one operator at a time. `Noetherian.grid` stabilizes the
  leading coefficient modules of an increasing chain simultaneously
  in all degrees.
* `Noetherian.prime_free` saturates a submodule by factorials.
  This ascending chain stabilizes. Bézout cancellation then shows
  the quotient has no p-torsion for any sufficiently large prime.
* `Noetherian.uniform` gives one finite exceptional set for
  all quotients by an increasing chain of stable submodules.
* `model` and `submodel` apply these facts to the
  [integral Weyl models](../PeriodSpecializationCenter/README.md).

No freeness over the arithmetic coefficient ring is required.
