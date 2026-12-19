# Affine descent for formal relative de Rham cohomology

Import `PeriodAffineDescent`. The namespace is
`SharpPeriods.AffineDescent`.

* `Trivializations` describes a finite principal cover of a
  single omitted intersection. On each principal open choose one
  retained vertex. Adding that vertex to any smaller intersection
  induces a surjection after inversion, with the prescribed inverse
  image of the ideals. `Near` gives this condition by clearing
  denominators. `near_of_inverse` deduces it from a local inverse
  when the ideals are zero.
* `LocalCover` requires these data separately on the intersections
  indexed only by omitted charts, including the relative intersections.
* `smooth` and `singular` prove that restriction to the retained
  charts is an isomorphism on formal relative de Rham cohomology.
  The latter uses intrinsic cohomology of arbitrary finite-type
  algebras over a complex base algebra.
* `bijective` allows a change of coordinate rings on the retained
  charts. `verified` also preserves the ordinary period pairing.

## Proof

For a fixed omitted intersection, lift the principal generators
to one of its smooth ambient presentations. Restrict them over
the corner. The additional Čech differential commutes with the
original total differential, and the augmented rows in the new
direction are exact on all completed forms. This last assertion
uses `Koszul.completed_affine` through `PeriodLocalization`.

On each nonempty principal intersection, adjoining the chosen
vertex induces an isomorphism on intrinsic cohomology. The
supported complex of the diagram obtained by adjoining that
vertex is acyclic by a one-vertex contraction. Smooth comparison
transfers acyclicity to the original localized complex. The
finite double-complex argument `Patches.decompose` then descends
acyclicity to the entire corner. The filtration by omitted
vertices in `PeriodSubcover` completes the proof.

The method allows overlaps which need several principal opens.
No compatible system of smooth generators or local inverses on
the full cover is required.
