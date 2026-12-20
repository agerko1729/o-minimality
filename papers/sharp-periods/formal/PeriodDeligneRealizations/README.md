# A filtered realization for smooth relative pairs

`SharpPeriods.DeligneRealizations.verified` constructs a single smooth algebraic stratification through any fixed cohomological degree for a separated smooth family with smooth closed marking over a finite-type affine complex base. The ambient total space is quasi-compact. Both constituent schemes of each fiber must satisfy `DeligneTerms.Pure`.

The theorem chooses the affine cover and all algebraic comparisons. Each stratum carries an arithmetic flat algebraic bundle with a derived de Rham comparison to relative Betti cohomology. One algebraic frame realizes both intrinsic filtrations of the original fibers by the actual scheme-theoretic base change. The theorem identifies the section class for **every** algebraic vector in the frame. The double grades are free, and differentiation preserves weight and satisfies Griffiths transversality. Neither a filtration on the family nor a comparison of generic and special flags is required as input.

This result concerns the restricted family on each stratum. It leaves boundary admissibility and general unmarked purity open.
