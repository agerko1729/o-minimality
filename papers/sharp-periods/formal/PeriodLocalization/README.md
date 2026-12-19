# Localization of completed relative differential forms

Import `PeriodLocalization`. The namespace is
`SharpPeriods.Localization`.

* `etale` proves base change of every exterior degree along a
  flat formally étale algebra map. `localized` applies this
  result to any multiplicative set.
* `extended_order` identifies the filtrations of a module by
  powers of an ideal and by powers of its extension.
* `verified` identifies the completion of localized forms with
  the completed forms of the localized algebra. Its formula on
  finite representatives specifies the identification uniquely.
* `Sections.transfers` and `Sections.restrict` prove naturality
  for compatible restriction maps. The latter uses the explicit
  maps on principal opens from `PeriodKoszul`.

These results hold for arbitrary commutative rings. The argument
uses Mathlib's base change theorems for Kähler differentials and
the full exterior algebra. Flatness preserves the inclusion of the
degree under consideration. Wedges of differentials coming from
the original ring span that degree over the enlarged ring.

The order of the operations matters. Here the forms are first
localized and then completed along the extended ideal.
