# Relative cohomology of smooth affine families

`SharpPeriods.AlgebraicBundleDescent.verified` proves `Claims` for a smooth algebra over a smooth affine complex base with a commuting differential coordinate frame. The Gauss–Manin module on relative de Rham cohomology is holonomic and satisfies the integral Weyl center criterion. Over a domain it has a finite independent generating family after inverting one nonzero base element.

`Mayer.lean` adapts the principal affine cover argument of `PeriodSmoothDescent` to relative Kähler forms. `Binary.lean` expresses the two restrictions and their overlap as a complex with three rows. The wedge signs and the action on the overlap are chosen so the restriction map respects the Gauss–Manin action. The root module applies this construction along the standard smooth cover supplied by `PeriodAlgebraicBundleRelative`.

The argument uses the cohomology of the entire series of forms. The statement of `Claims` does not assert comparison after specialization.
