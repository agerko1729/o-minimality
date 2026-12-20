# Holomorphic primitives and the maximum principle

`SharpPeriods.PurePotential.verified` gives a local holomorphic primitive for closed one-forms in an analytic coframe. It also gives the maximum principle for the imaginary part of the primitive, and a compactness argument for globally defined real potentials.

The local coordinates are a local homeomorphism into a finite-dimensional complex vector space. Holomorphic functions are represented by analytic germs in these coordinates. `Primitive` solves the Euler equation for each coefficient and uses symmetry of second derivatives to prove that the solutions are closed. Contracting with the radial vector then produces a scalar primitive. `Models` passes the coefficient equations between the coordinate space and the original domain.

`Maximum` applies the maximum modulus principle to the exponential of the normalized primitive. At a local maximum of the imaginary part the whole primitive is locally constant and every coordinate derivative vanishes. The entry module descends this local principle under continuous open maps. On a compact locally connected space, each connected component is compact and open. The locus of the maximum in each component is both open and closed, hence fills the component.
