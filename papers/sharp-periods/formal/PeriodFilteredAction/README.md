# Filtered left differential modules on the canonical realization

`SharpPeriods.FilteredAction.verified : Claims` combines the [mixed comparison certificate](../PeriodMixedGlobal/README.md) and the [specialization theorem](../PeriodSpecializationCategory/README.md). For a given relative pair on a smooth stratum, supply an image with its derived comparison, a left action inducing its connection, a filtered left module structure, and a graded polarization. The theorem accepts either of the following regularity inputs.

* The underlying connection satisfies the algebraic regular-singular curve test.
* The actual modules on an open cover arise on strata of a specialization category satisfying `SpecializationCategory.Operations`. This route derives the curve test, including at infinity.

Then the canonical realization has a filtered left module structure with the same mixed data under the unique algebraic comparison. The comparison respects the original left action, Hodge and weight steps, index offsets, integral and rational structures, and sheaf and derived maps.

[Order](Order.lean) proves that the commutator definition of differential order agrees with the filtration by the number of derivations. [Modules](Modules.lean) upgrades Griffiths transversality to the full order law and identifies algebraic bifiltrations with filtered left actions. [Theorem](Theorem.lean) gives the comparison with both choices of regularity input.

The category hypothesis is a sufficient fragment of mixed Hodge module operations. The certificate does not assert the existence of those operations or the existence of polarized mixed data on arbitrary relative images.
