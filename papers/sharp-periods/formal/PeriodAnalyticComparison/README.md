# Agreement of the analytic de Rham comparison maps

`SharpPeriods.AnalyticComparison.verified` compares realizations on the same smooth stratum, with the same specified relative Betti system. An algebraic comparison induces an isomorphism of the full analytic de Rham cochain complexes. The comparison squares commute for the horizontal sheaves, the derived realizations, and the complexification of the rational relative cohomology sheaf. The statement for different shifts first puts the two maps in the same degree.

* [Forms](Forms.lean) and [Complex](Complex.lean) construct the cochain map for any flat algebraic morphism. On each probe the map contracts the original form with the pulled-back horizontal dual. It commutes with exterior differentiation and with the degree-zero inclusion of horizontal sections. [Isomorphism](Isomorphism.lean) proves invertibility on cochains when both directions are flat.
* [Homology](Homology.lean) and [Faithful](Faithful.lean) show how the comparison can be tested on degree-zero cohomology. Faithfulness here uses that the objects are isomorphic to sheaves placed in one degree.
* [Derived](Derived.lean) compares the original derived maps. [Rational](Rational.lean) uses the actual complexification of the rational higher direct image. [Recovery](Recovery.lean) proves that commutativity in the derived category is equivalent to agreement on the given period pairings.

`regular` gives the unique compatible algebraic isomorphism when one realization satisfies the rational curve test and the other is regular singular. `compatible` applies directly to an available algebraic comparison. These are statements on smooth strata with the specified comparison maps and stable Betti system.
