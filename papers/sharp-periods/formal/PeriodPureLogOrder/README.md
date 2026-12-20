# Algebraic logarithmic forms and relative periods

`SharpPeriods.PureLogOrder.verified` identifies the first Hodge step of a marked smooth open curve using algebraic pole conditions. The ambient curve is smooth, integral and projective over ℂ. The test applies to every presentation in `PeriodPureThirdKind`.

* `Divisor` tests a fraction η/q at a character v of the chart ring. For a local parameter w, the test requires η/q − c dw/w to be regular after clearing denominators by a multiplier nonzero at v. It is equivalent to an at most simple pole of residue c. `Residues` includes existence of a jet at each character, the test for every jet, and equivalence of vanishing residue with algebraic regularity.
* `Section` imposes these algebraic conditions on two fractions and checks their compatibility across the overlap. Each such pair defines a logarithmic form. If the specified residues vanish outside the punctures, a pair exists precisely when the sum of those residues is zero.
* `periods` tests the class by integration against actual relative cycles. The integral condition uses holomorphic primitives off the punctures, with no additional analytic pole hypothesis. The resulting classes are exactly F¹, and the coefficients c are the puncture periods divided by 2πi.

The local algebraic tests quantify over complex points in the two charts and use fractions whose denominator has only finitely many zeros there.
