# Local regularity of a meromorphic differential

`SharpPeriods.PureValuation.verified` compares algebraic and analytic regularity at a complex point of an affine chart of an algebraic curve. A jet supplies an element w generating the maximal ideal after multiplication by an element s that equals 1 at the point. The parameter data in the two affine charts of a projective curve supply such jets at every complex point.

* `Jet` finds a chart function with nonzero derivative by writing the analytic coordinate as a quotient in the given chart. The Leibniz rule expresses every differential times s² as a multiple of dw modulo w. It follows that w has a simple zero and that a differential vanishing on the tangent line is divisible by w after multiplication by s³.
* `Factors` shows how division by w lowers the order of a denominator by one. It also compares holomorphic extension with analytic divisibility of the numerator density.
* `criterion` proves the converse by induction on the finite order of the denominator. Algebraic regularity of η/q means that s′η = qm for some differential m and some s′ nonzero at the point.

The comparison takes place at complex points. The finite order assumption excludes denominators that vanish throughout a neighborhood.
