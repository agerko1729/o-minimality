# Complex projective space in every dimension

`SharpPeriods.PureProjective.verified` applies to the projective scheme of the standard polynomial grading over ℂ, with empty marked part. In every dimension d the structure morphism is smooth and proper. The Betti number in degree k is 1 if k is even and 0 ≤ k ≤ 2d. It is 0 otherwise.

The canonical filtration obtained by integration is strict on the de Rham complex. In degree 2n it is full up to step n and zero thereafter. Its conjugate is computed with the actual integral Betti lattice. The two filtrations satisfy opposition, and an integral polarization exists. The theorem does not identify a chosen polarization with a cup product.

[Cover](Cover.lean) gives the affine chart presentation of a standard projective scheme, including every nonempty intersection. [Rows](Rows.lean) combines the [diagonal calculation](../PeriodPureBott/README.md) with the [scheme-pair row comparison](../PeriodPureCoordinates/README.md). [Isomorphism](Isomorphism.lean) transports a presentation along a scheme isomorphism.

[Space](Space.lean) constructs the smooth proper scheme and transfers the resulting groups through perfect integration. The [main theorem](../PeriodPureProjective.lean) also treats a scheme fiber isomorphic to this projective space in the geometric period language, when the marked fiber is empty. It uses the comparison that respects the integral lattices and gives the dimensions and steps directly on the singular period space of the pair.
