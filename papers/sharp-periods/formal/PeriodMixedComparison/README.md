# Transport of specified mixed Hodge data

`SharpPeriods.MixedComparison.verified` compares two regular-singular algebraic realizations of the same relative Betti system on a smooth stratum. The first carries a specified `HodgeBundles.Bifiltered` and a graded polarization. The unique algebraic comparison transports these data to the second realization. In particular the second satisfies `GeometricPeriods.Image.Graded`.

* [Cohomology](Cohomology.lean) proves that the comparison agrees on every cohomology class and preserves the integral lattice and its rational span.
* [Filtrations](Filtrations.lean) retains the weight steps, the entire descending Hodge filtration, the index offsets, and the induced steps. It proves weight stability and Griffiths transversality for the transported subbundles.
* [Polarization](Polarization.lean) expresses the data on the common Betti fibers. Equality in `Data` includes the specified grading, conjugations, bilinear polarizations and all the flags.
* [Retractions](Retractions.lean) and [Sections](Sections.lean) recover membership in a split algebraic subbundle from membership on complex fibers. [Strict](Strict.lean) proves that two prescribed systems of subbundles match strictly on every open exactly when the corresponding flags agree on every Betti fiber. Each matched pair of steps then has a unique isomorphism commuting with the inclusions.

The uniqueness claim for the graded polarization fixes the complete Betti data of the source. The result makes no claim that an unfiltered local system determines its own Hodge filtration, weight filtration, or polarization.
