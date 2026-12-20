# Countable tests on affine varieties

`SharpPeriods.VeryGeneral.verified` proves `Claims` over an uncountable algebraically closed field. For a countable sequence of countable sets of functions on an affine variety, pointwise eventual vanishing implies eventual uniform vanishing in the reduced coordinate ring. The ambient algebra may have nilpotents.

The proof uses the countable version of the Nullstellensatz. The spectrum lemma for countably spanned vector spaces shows that a countably generated field algebra has only scalar elements. To detect membership in a prime ideal, `prime` inverts the nonzero test functions in the fraction field of the prime quotient and then specializes at a maximal ideal. `detect` uses one such specialization for each minimal prime over the given ideal. `uniform` takes a common threshold for the resulting finite collection.

This is qualitative. The proof supplies no numerical upper bound on the threshold.
