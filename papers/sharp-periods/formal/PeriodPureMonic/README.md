# Smooth monic covers of the projective line

The entry point is `SharpPeriods.PureMonic.verified`.

A `Data m d` consists of two monic equations of degree `m+1` in a second variable, with polynomial coefficients in the first variable. They agree after the substitution `(x,y) ↦ (1/x,y/x^d)` and multiplication by the indicated Laurent monomial. The weight `d` is positive.

* `Basis` computes the transition on the power basis of each quotient algebra.
* `Charts` uses the Jacobian criterion and the differential generator of `PureAdjunction` to compute the transition on one-forms.
* `Table` pairs the powers in reverse order. The two coherent rows have dimensions `(1,g)` and `(g,1)`, where `2g=m((m+1)d−2)`.

The geometric statement applies to absolute smooth separated schemes with these two affine opens, quasi-compact underlying scheme and compact space of complex points. It gives strictness, the Hodge numbers, the polarized integral Hodge structures, and the signed cup form in degree one. `PureMonicProj` constructs the corresponding projective scheme.
