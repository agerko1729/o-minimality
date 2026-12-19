# Independence of the affine cover of a scheme pair

Import `PeriodCoverIndependence`. The main namespace is
`SharpPeriods.CoverIndependence`.

Take a complex scheme locally of finite type with affine diagonal,
a closed immersion into it and a map to an affine complex base.
Separated families of finite type over affine bases of finite
type satisfy the scheme hypotheses. Supply two finite affine
covers and their intersection rings, as constructed in
`PeriodSchemes`.

* `compare` canonically identifies the embedding-independent
  formal relative de Rham cohomology groups in every degree.
  The comparison is linear over the base algebra.
* `compose`, `compare_self`, `inverse` and `via_eq` give
  coherence across three covers and independence of the
  intersection rings used on the enlarged cover.
* `Refines.canonical`, `Refines.unique` and
  `Refines.bijective` identify the comparison with the
  restriction map for any choice of subordinate indices.
  The index map need not preserve order or be injective.
* `same` compares the entire ordinary relative period pairings
  on each base domain, for a nonzero base algebra of finite
  type. Frames for the two families can be chosen independently.
* `verified` collects composition, identity, compatibility with
  refinement and preservation of periods.

## Proof

At each affine intersection of the enlarged cover, use the
principal-open basis of its prime spectrum and compactness to
extract a finite principal cover subordinate to retained charts.
The elements defining these opens generate the unit ideal.
The universal property of the affine intersections gives
inverses after localization. This argument takes place on
schemes and also applies to nonreduced relative subschemes.

Apply `PeriodAffineDescent` to both restrictions from the
union of the covers. To prove coherence, first show that the
signed changes of indices compose. The proof characterizes
each sign by the singleton augmentation, the support condition
and compatibility with the Čech differential. Smooth comparison
passes the composition identity to intrinsic classes. Enlarging
a subordinate refinement proves uniqueness, and using the union
of three covers proves the cocycle identity.

The period comparison uses actual integration on fiberwise
ordinary relative singular classes. This result concerns the
formal relative de Rham model. It does not identify the model
with a mixed Hodge module.
