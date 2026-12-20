# Graded Noether normalization

`SharpPeriods.PureNormalization.verified` constructs a system of algebraically independent linear forms in a standard graded complex domain. Their number is both the Krull dimension and the transcendence degree of the ring. The ring is integral over the polynomial algebra on these forms.

`System` records two further consequences useful on projective charts. Every prime containing the new forms contains all the original generators. After mapping to any complex algebra and multiplying the coordinates by a common element, integrality of the new coordinates over a base algebra implies integrality of the original coordinates.

`Homogeneous`, `Coefficient` and `Integral` produce a monic equation from a homogeneous relation by choosing an exterior direction. `Elimination` repeats the step until the remaining forms are independent. `Extension` and the entry point compare dimensions using chains of prime ideals and transcendence degree.
