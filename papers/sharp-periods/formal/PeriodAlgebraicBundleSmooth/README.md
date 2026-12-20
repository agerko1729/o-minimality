# Whole-chart comparison for a relatively smooth pair

`SharpPeriods.AlgebraicBundleSmooth.verified` proves the closed
proposition `Claims`. A `GeometricPeriods.Pair` carries the family,
closed marking, degree, and homological stability on a smooth base.
The target may be any regular singular de Rham realization of this
pair, including `GeometricGlobal.image`.

* For a relatively smooth diagram with a comparison of homology and
  its transport with the pair in all degrees, `near` and `models`
  construct the lower-degree models needed for faithfulness. They
  use finitely many bundle charts of the canonical realizations near
  each prime ideal. `chart`, `agrees`, and `derivative` give the
  base-linear integration isomorphism and its differential on a
  whole affine bundle chart.
* `smooth_region` derives relative smoothness of every intersection
  algebra from smoothness of the two scheme morphisms to the base.
  The argument uses the scheme lifting property of the intersection.
* `sections` and `period` identify the completed relative de Rham
  cohomology of any affine cover over the chart with its algebraic
  bundle sections. `faithful` and `unique` give the two directions
  separately. This application needs no extra diagram comparison.
