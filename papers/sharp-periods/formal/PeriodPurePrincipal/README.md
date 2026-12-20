# Matching the two local expressions

`SharpPeriods.PurePrincipal.verified.principal` constructs a rational differential on each of two affine charts of a projected curve, with residue one at a specified point and zero at all other points. On the overlap their difference is an algebraic regular one-form. The difference is computed in the Kähler module after clearing both denominators. The analytic values agree with that calculation wherever the denominators are nonzero.

The projection coordinates \(t,s\) satisfy \(ts=1\) on the overlap. A pole over \(t=c\) is described by the two denominators \(t-c\) and \(1-cs\). Powers of \(s\) clear denominators from the first chart into the second. This allows interpolation of the numerator of the second logarithmic expression modulo the pole. The formulas work for \(c=0\), and swapping charts handles points at infinity.

A single prescribed residue usually leaves a nonzero difference class on the overlap. `PeriodPureThirdKind` cancels this obstruction for residue data of total sum zero.
