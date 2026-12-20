# Specialization of completed cohomology

`SharpPeriods.AlgebraicBundleRestrictionBasis.verified` constructs a generic principal open with an algebraic frame of completed Čech cohomology on a smooth integral base with a coframe. On a smooth base where total cohomology is free, any given frame in an individual degree yields bijective Betti period rows at every complex point. The assertion applies under the hypothesis `AlgebraicBundleEnvelope.Piecewise` on supported intersections, allowing unions and contractions.

`Special` records a Cartesian specialization of the diagram and a compatible basis of the completed complex at the point. `sequence` specializes along regular principal cuts and a final localization. `Special.bijective` uses the perfect period pairing over the point and naturality of integration.
