# Ramified meromorphic points and surjective scheme covers

`SharpPeriods.BoundaryPuiseux.verified : SharpPeriods.BoundaryPuiseux.Claims` is the closed target.

* Every monic polynomial with meromorphic coefficient germs at the origin splits completely after a power substitution. Analytic coefficients give analytic roots. The ramification index `Alteration.Clusters.common r` depends only on the degree `r` and equals the product of the first `r` factorials.
* A finite field extension of the field `CurveTest.DiscGerm.K` embeds back in that field with the same substitution of degree determined by the extension dimension.
* For any scheme morphism locally of finite type, a meromorphic field point lifts after ramification precisely when its scheme point is in the image.
* For any surjective morphism locally of finite type, `criterion` applies the full `BoundaryOverlap` criterion to a specified logarithmic presentation over the source. It proves the required lifting property. The morphism need not be finite or étale.

## Proof

`Roots` translates a polynomial by the mean of its roots. The minimum ratio of a nonzero coefficient order to its distance from the leading degree determines a power substitution and a scaling. The normalized polynomial at zero has at least two distinct roots. The implicit coprime factorization theorem splits its analytic germ into two lower-degree factors. Induction and a common multiple combine the two root lists. A power of the parameter clears the poles of a meromorphic family.

`Theorem` lifts the eventual factorization to a polynomial identity in the germ field. It embeds a finite extension by the primitive element theorem, takes a finite extension point in an affine patch of the fiber by Zariski's lemma, and composes the resulting lift with the projection. A pointwise condition on the scheme image is sufficient because the pullback along the field point is nonempty.

The compactification, logarithmic charts and individual step extensions in `BoundaryOverlap.Patch` remain hypotheses of the last result. These arguments do not construct a resolution of singularities or a mixed Hodge module. The ramification bound for a single polynomial does not bound the degrees of the points chosen on arbitrary fibers.
