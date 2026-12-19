# Descent for completed affine diagrams

Import `PeriodLeray`. The namespace is `SharpPeriods.Leray`.

An injective map of chart indices selects a subcover and may
reorder its charts. The supported subcomplex consists of cochains
that vanish when every chart index is selected. A corner is a
fixed set of omitted vertices together with all subsets of the
selected vertices. The relative vertex counts as omitted, so the
same argument treats the boundary of the pair.

* `Rows.acyclic` passes from horizontal acyclicity on a supported
  subcomplex to total acyclicity.
* `restriction` proves bijectivity on cohomology when the
  supported subcomplex is acyclic.
* `subcover` reduces this to exactness on every augmented corner.
* `Coordinates.primitive` proves exactness of a corner when its
  rings are localizations at products of principal generators and
  the ideals are extended from the common ring. The generators
  need cover only the ideal-zero locus.
* `verified` gives total acyclicity and bijectivity on cohomology
  directly for a subcover that is principal on every omitted
  intersection.

The proof first filters by the number of omitted vertices and
then by exterior degree. The sign `factor` accounts for the
positions of the fixed vertices in the ordered intersections.
After this change of signs, the identification of localized forms
carries the horizontal differential to the augmented differential
of `Koszul.completed_affine`.

These results apply to the given rings and ideals even when the
rings are singular. A comparison for classes defined using
polynomial ambient embeddings requires an additional argument.
