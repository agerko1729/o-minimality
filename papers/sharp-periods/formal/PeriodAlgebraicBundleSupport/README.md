# A perfect pairing for completed Čech cohomology

`SharpPeriods.AlgebraicBundleSupport.verified` asserts that integration identifies the completed algebraic cohomology of a compatible polynomial presentation with the complex dual of singular diagram homology, in each degree. The base is a point. No smoothness of the diagram algebras is imposed. The defining ideals of the presentation must satisfy `AlgebraicBundleMotion.Supported`, which permits closed unions and contractions as well as smooth supports.

The map `descend` restricts the formal cochains to ordinary Kähler forms in the coordinate algebras. `perfect_term` compares their integrals with completed integration on the corresponding closed support. `perfect` uses the filtration by ordered intersections and the comparison between semialgebraic and ordinary singular cochains. The final step projects both complexes to one degree. It does not claim a comparison theorem for the ordinary Kähler complex of a singular scheme.
