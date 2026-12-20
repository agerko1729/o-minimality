# Algebraic Hodge filtrations on a smooth scheme

The entry point is `SharpPeriods.HodgeBundles.verified : SharpPeriods.HodgeBundles.Claims`. Start with a smooth complex scheme, a locally free sheaf of modules of finite type carrying a flat algebraic connection, and a comparison with a Betti system. The comparison identifies the fibers and the sheaf of local flat sections.

## From sheaves to local variations

- `Sheaves` proves exactness of the stalk functor on a short exact sequence of sheaves of modules. A locally free quotient of finite type gives a retraction of the inclusion on every stalk. The resulting complex fiber maps preserve rank, and images are spanned by the classes of local algebraic sections.
- `Weights` constructs the flat connection on an invariant subsheaf. A horizontal dual restricts to a horizontal dual. A horizontal section maps to a horizontal section. Two simultaneous local trivializations then identify the Betti image as a parallel subspace.
- `Projection` builds a holomorphic retraction onto the column space of a varying rectangular matrix. It uses a fixed left inverse at the center of the neighborhood. The retraction descends to a graded piece, and its derivative takes values in the preceding Hodge step.
- `Flat` forms this matrix by evaluating algebraic sections in a flat dual frame. `Flat.variation` computes the derivative on an arbitrary holomorphic curve by an algebraic tangent field. `Flat.projector` uses Griffiths transversality for the sections. The rank and local constancy arguments work also for steps of rank zero.
- `Filtration` supplies `Part.ofQuotient`, `Bifiltered.filtration` and `FilteredLeft.algebraic`. The latter starts with the order filtration on finite-order differential operators. `Realizes.parallel` and `Realizes.charts` derive the parallel weight filtration and the tests for holomorphicity and Griffiths transversality on every weight quotient. `Polarized.system` combines these with the fiber polarizations.

## Transport and sharpness

`Betti.travels_iff` identifies all transported Betti functionals with the intrinsic horizontal transport. `Betti.branch_iff` compares the resulting relations on a semialgebraic incidence, including restrictions crossing charts. `Polarized.rational` derives rational exponents using the integral lattice, polarization and curve regularity. `Polarized.global`, `Polarized.local_graph` and `Polarized.stratum` give the corresponding graph and sharp-language results.

The comparison, the identification of fiber filtrations, an integral lattice, the pointwise polarization conditions, parallelism of the forms and regular singularity are inputs to this criterion. The construction of the analytic projectors and frames is internal. The criterion requires no definability assumption on the comparison and no assumption of trivial monodromy on the entire bundle.
