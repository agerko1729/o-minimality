# Limit of the logarithmic Hodge step

The grouped target is [`SharpPeriods.MarkedDisc.verified`](Theorem.lean). Write each marked ratio as \(z^a\exp h(z)\) on a small disc. [Euler.lean](Euler.lean) identifies the holomorphic Euler logarithmic derivative with the fraction-field expression and its residue with the integer \(a\).

[Monodromy.lean](Monodromy.lean) computes actual transport on the exponential cover and the log of the positive turn. [Limit.lean](Limit.lean) moves the logarithmic step back to a reference fiber, removes the exponential of the monodromy logarithm and gives holomorphic graph coordinates at zero. [Canonical.lean](Canonical.lean) proves that these coordinates are independent of all choices of local logarithms for a fixed lifted reference point. The limiting step still complements the span of the marks.

[Kummer.lean](Kummer.lean) treats the punctured line with marks \(1,z\) as \(z\to0\) and proves non-splitting on every finite power cover.
