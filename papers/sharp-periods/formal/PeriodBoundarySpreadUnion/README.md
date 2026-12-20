# Admissibility for families of reducible rational curves

`SharpPeriods.BoundarySpreadUnion.verified : Claims` gives a finite
smooth affine frontier stratification of the base. On each stratum
it constructs the graded-polarizable mixed variation of **actual
relative singular cohomology in degree one**, with both
meromorphic-disc conditions. The filtrations agree on every fiber
with the intrinsic ones from
[BoundaryCanonical](../PeriodBoundaryCanonical/README.md).

For affine finite-type complex algebras `A → R`, the input `Points`
tests only the ordinary complex fibers. On **each** irreducible
component its function field must be rational of transcendence
degree one, and none of the finitely many specified closed
markings may contain the component. Singularities and intersections
of the components are allowed. Empty fibers and nonreduced
equations are allowed. The conclusion includes absolute cohomology
and all the given markings on the same partition.

* `Open` spreads the individual conductors, evaluations, and
  finite maps. It treats the cross-component equalities and
  separating units simultaneously. Clearing torsion before
  finite étale extension preserves joint detection of nilpotents.
  The result is the input to
  [BoundaryAtlas](../PeriodBoundaryAtlas/README.md).
* `Theorem` applies
  [BoundaryBranches](../PeriodBoundaryBranches/README.md)
  to convert ordinary complex-point tests to tests over the
  algebraic closures of generic function fields. Common principal
  opens and Noetherian induction give the frontier partition.
  `many` handles a finite list of families, pullbacks to another
  base, and auxiliary selectable conditions, using the more
  general field tests.

This is a geometric construction of the two-step variation.
It assumes neither a labeled normalization nor an admissible
filtration. It does not construct Saito's mixed Hodge category
or assert an identification with an independently supplied Hodge
filtration.
