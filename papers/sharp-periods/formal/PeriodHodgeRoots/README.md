# Simultaneous roots on a ramified curve

[Theorem](Theorem.lean) proves `SharpPeriods.HodgeRoots.enumerate`.
Given the rational coefficient functions of a monic degree-$m$
polynomial, it lists all roots with multiplicities as meromorphic
germs after the substitution $z\mapsto z^e$. The polynomial identity
holds on a punctured neighborhood of zero. The closed certificate is
`SharpPeriods.HodgeRoots.verified`.

[Regular](Regular.lean) proves that an algebraic implicit germ in one
variable vanishes locally or is a monomial times a regular unit.
Division by the coordinate decreases the analytic order. The
[cluster construction](../PeriodAlteration/Roots.lean) then separates
the roots recursively, using the common exponent
$e=\prod_{j=1}^m j!$. No squarefreeness hypothesis is needed.

`fractions` also works for coefficient germs that are quotients of
regular implicit germs with denominators nonzero near the puncture.
Scaling each root by the product of the denominators makes all
coefficients regular. Dividing the resulting roots by that product
after substitution gives the required meromorphic germs.
