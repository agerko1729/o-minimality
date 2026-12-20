# Free Kähler differentials and affine transitions for curves

The declaration `SharpPeriods.PureCurve.verified` in [PeriodPureCurve.lean](../PeriodPureCurve.lean) records the algebra used in the curve calculations.

For an algebra whose Kähler module has a specified generator and dual derivation, the complex in degrees zero and one identifies with two copies of the algebra. Its differential is the derivation, and higher form modules vanish. Pullback acts on degree-one coefficients by the chain rule. The proofs apply to the ordinary form modules used by the integration comparison.

For the two polynomial charts with overlap the Laurent ring, the maps send the coordinate to `T 1` and `T (-1)`. The differential `delta s` subtracts the second restriction multiplied by `T s` from the first. Its kernel is explicitly parametrized by the coefficients in powers 0 through `s`. Its cokernel has coordinates on the missing powers strictly between `s` and 0. Their dimensions are max(0, s+1) and max(0, −1−s) for every integer s.

These computations give the off-diagonal vanishing for the two charts of the projective line. The differential of the reciprocal coordinate contributes a factor −T⁻². The group is about the affine rings and their transitions. Identifying the charts with opens in a scheme and computing its integrated filtration require the additional Čech comparison.
