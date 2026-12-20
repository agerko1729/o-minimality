# A smooth affine diagram over one affine base

`SharpPeriods.Hyperdescent.Pair.Atlas.verified` constructs a finite
diagram over Spec K for every morphism from a finite-type complex
scheme to this affine base, every closed marking and every finite
height N. Here K has finite type over ℂ. There is no separatedness
or smoothness condition on the input pair.

The two augmented hypercovers supply 2N positive terms. Each term is
affine and smooth over ℂ. Taking its global coordinates produces a
K-algebra. The signed cancellation on two-step composites holds
already on the homomorphisms of K-algebras. The comparison is
independent of the choice of presentation of each affine term.

At a character x of K the diagram uses ordinary singular chains on
the actual character fibers, with the usual pointwise topology.
For k + 2 ≤ N, augmentation computes the relative Betti space in
degree k on the scheme-theoretic fiber at x. `Layout.linear` and
`Layout.classes` identify the linear and quotient presentations
of this comparison. Smoothness of the individual fibers over K
is a separate issue.
