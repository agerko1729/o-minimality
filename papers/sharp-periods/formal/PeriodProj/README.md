# Projective charts and finite cohomology

For a commutative base ring $A$ and a family $p$ in an $A$-algebra, take
the subalgebra of the localization at a product of coordinates generated
by the ratios $p_i/p_j$ with $j$ among the inverted coordinates. This
defines the chart on each nonempty intersection. All the results are
in `SharpPeriods.Proj`.

* [Overlaps](Overlaps.lean) constructs the localization hypotheses for
  chart intersections. The standard polynomial chart maps onto each
  chart even when the coordinate ring has zero divisors.
* [Standard](Standard.lean) and [Naturality](Naturality.lean) identify
  these charts with Mathlib's homogeneous localizations for a graded
  algebra generated in degree one. The ring isomorphisms commute with
  Mathlib's restriction maps.
* [Finiteness](Finiteness.lean) proves `projective_forms` for every
  exterior degree of relative Kähler differentials. It also proves
  `projective_modules` for chartwise finite modules with compatible
  localization maps. The coordinate set is finite and the base ring
  Noetherian.

The conclusion is finite generation of Čech cohomology over the base,
expressed in terms of representatives modulo boundaries. No smoothness
or choice of graded presentation of the sheaf is required. This proves
a finiteness input for projective Gauss–Manin calculations. Comparing
these calculations with a direct image of mixed Hodge modules requires
additional arguments.
