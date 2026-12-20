# Canonical filtrations and both boundary tests from a Betti diagram

`SharpPeriods.SaitoDiagrams.verified : Claims` considers an arbitrary stable geometric pair over a smooth base. Its flat rational comparisons with known families can be jointly generating or jointly separating. No individual map has to be surjective or injective.

* For a jointly generating family there is a compatible mixed structure exactly when the combined kernel is a mixed subobject of the known direct sum on each fiber.
* For a jointly separating family the analogous condition is on the combined image in the known direct sum.
* With both families, the exact criterion is that every composite between known fibers be a mixed morphism.

The unknown pair is supplied without filtrations. The resulting structure is unique among all mixed structures compatible with either family. The formulas for W and F are sums of images and intersections of inverse images. From ordinary graded-polarized realizations on one side Lean constructs the realization of the pair in every effective interval containing its weights. Admissibility on one side gives **both** boundary conditions on the whole smooth base. No bound by the cohomological degree, common input interval, further stratification or test on the unknown pair is necessary. The separate conclusion in the more restrictive `DeligneStrata.Variation` convention includes its bound by cohomological degree.

For generation, horizontal images locally generate the sections of the joint steps. Hodge symmetry gives constant ranks. On each grade the polarization is induced by the lift orthogonal to the kernel. For separation, partial intersections are algebraic subbundles by `PeriodSaitoPreimages`. Each grade receives a sum of pulled back polarizations. Primitive integral normalization respects path transport on either side. Finally `PeriodSaitoJoint` supplies the disc theorem.

The statement does not assert existence of such a geometric presentation for every pair.
