# Changing coordinates at a puncture

`SharpPeriods.PurePole.verified.invariance` proves that both the logarithmic Hodge step and the meridian period map are independent of the compatible conformal atlas. At a puncture the two centered coordinates differ by multiplication by a holomorphic unit. The difference of their logarithmic derivatives is holomorphic, so their primitives differ by a holomorphic function up to locally constant branch terms. This argument preserves the meridian evaluations even on classes without logarithmic representatives.

`ramification` computes the coefficient of the simple pole in \(g\,df/f\) as the value of \(g\) times the local order of \(f\). `removable` starts with simple pole expansions on deleted neighborhoods and continues the differential across any remaining points with zero residue. It retains the original values wherever the differential is already holomorphic. These facts allow algebraic projection coordinates that ramify at marked points.
