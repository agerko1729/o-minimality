# Meromorphic frames on curves

`SharpPeriods.ApparentMeromorphic.verified` produces a finite extension of a localized connection from meromorphic fundamental matrices on transverse arcs. The conclusion includes flatness and identification of the localization with the original system.

`extend` treats a holomorphic function on a punctured complex disc with definable level sets. The proof adapts the omission argument in `PeriodCurveComparison` to a bounded disc. A nonconstant function has finite levels by the identity theorem and sharp finiteness of connected components. Baire's theorem gives an omitted disc near the puncture, so the reciprocal of a translate has a removable singularity.

`Mer.poles` clears the poles of the matrix and its inverse with one sufficiently large power of a vanishing analytic function. `Track.bound` first multiplies a basis vector by that power, then differentiates its pairings with the horizontal columns. The inverse matrix recovers the derivatives of the original vector after a second multiplication by the same power. This gives vanishing jets for all numerator expressions, at all orders at once.

`Curves` is an explicit hypothesis on the system here. It requires a horizontal frame on each indicated punctured arc. No uniform radius or pole order is needed.
