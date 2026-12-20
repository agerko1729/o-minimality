# Splitting and monodromy on families of singular rational curves

The closed certificate is `SharpPeriods.BoundarySplitting.verified : SharpPeriods.BoundarySplitting.Claims`.

In degree one the two Tate weights have a rational splitting respecting the Hodge filtration if and only if every ratio
\[
  \frac{b_j-a_k}{b_i-a_k}
\]
is a root of unity for the pairs of sections which have the same image or whose images are both relative marks. Here \(a_k\) ranges over the finite poles and \(b_i,b_j\) over the labeled sections. The test uses exactly the Betti lattice and Hodge filtration constructed by `BoundaryCurves`.

* `Integral` projects integral singular paths along the normalization. The paths between the indicated sections give relative cycles, as do the circles about the poles. If the first Hodge step is rational, the circle periods force every normalized logarithmic class to agree with its rational projection on these cycles. Exponentiation gives the necessary torsion conditions.
* `Corrections` uses functions on the enlarged marking to change the endpoint periods without changing the projected class. The torsion conditions allow these corrections to make all periods on an integral basis of the marked normalization rational. Clearing denominators and projecting proves sufficiency.
* `Labels` identifies the projected spaces with the zeroth weight step and the first Hodge step. They are complementary, so a rational Hodge splitting is equivalent to rationality of the first Hodge step.
* `Example` identifies \(1\) with \(t\) in the punctured affine line \(\mathbb C^*\), over \(\mathbb C\setminus\{0,1\}\), with no relative marks. Every fiber is singular. Splitting is equivalent to \(t\) being a root of unity. It holds at \(-1\) and fails at \(2\).
* `Theorem` proves that the parameter disc about \(0\) is an actual meromorphic disc. Its Betti monodromy on absolute cohomology has infinite order. In the convention of inverse dual transport it takes \(v\) to \(v-w\) and fixes \(w\). The latter class evaluates to \(2\pi i\) on an integral cycle. C1 and C2 hold on this disc and, by `BoundaryFamily`, on all meromorphic discs for every regular perverse realization.

These are pointwise splitting tests. No assertion is made that fiberwise splittings assemble into a horizontal splitting of the family.
