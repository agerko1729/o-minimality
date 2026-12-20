# Graded cohomology of a completed Čech pair

`SharpPeriods.AlgebraicBundleCompleted.verified` splits the cohomology of each total degree into and out of the ungraded total complex. The construction uses the signed Čech differential and the relative exterior derivative of the completed forms.

`grouped` orders the intersections and compensates for the signs on the rows. `away` restricts a localization theorem to any individual degree. `Slice.basis` shows that a basis specializes across an exact principal cut if the ungraded group is free. `Slice.torsion` removes torsion by the cutting function in one degree from surjectivity of the restrictions in lower degrees, without a freeness assumption.
