# Local simultaneous motion by homeomorphisms

`SharpPeriods.PureIsotopy.verified` strengthens the local motion result. A finite family of continuous points on a compact Hausdorff surface with a complex atlas, distinct at a chosen parameter, admits nearby ambient homeomorphisms carrying all initial labels to their new locations. Both directions are jointly continuous. At the initial parameter the homeomorphism is the identity.

`Plane` uses a radial Lipschitz cutoff in a disk. For a sufficiently small displacement the inverse equation is a contraction. `Surface` extends the displacement by the identity outside a compact coordinate disk. `Composition` moves the labels one at a time. The root file proves joint continuity of the inverses using compactness. The construction gives local trivializations for open complements and for relative points that stay distinct from the removed labels.
