# The generic locus of a finite covering

[Theorem.lean](Theorem.lean) gives `SharpPeriods.BoundaryFinite.verified : Claims`. For a dominant algebraic map between integral affine schemes of finite type over ℂ, suppose the extension of coordinate rings is algebraic. Equivalently for the application, one can supply an inclusion of the source ring into a field algebraic over the target fraction field, compatible with the ring map. The theorem produces a nonzero element of the target ring. Above its principal open, and after every further nonempty principal restriction, both bases are smooth and the map is finite, étale and surjective.

On each such open the [trace descent theorem](../PeriodBoundaryTrace/README.md) holds simultaneously for all pairs, all rational comparisons along the restricted map and all accepted systems upstairs. The choice of open is independent of those data. The conclusion concerns the generic locus. No extension across the omitted closed subset is asserted.

[Open.lean](Open.lean) uses characteristic-zero separability at the generic point, the étale locus and simultaneous integral multiples of finitely many algebra generators. The proof of surjectivity uses lying over.
