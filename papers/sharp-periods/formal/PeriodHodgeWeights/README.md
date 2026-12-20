# Algebraizing rational weight flags

[Theorem.lean](Theorem.lean) proves the closed result
`SharpPeriods.HodgeWeights.verified`. Work on a smooth Betti stratum
of an arbitrary algebraic pair. Take any regular realization of
its rational perverse layer, including the constructed one.

A field of subspaces of relative cohomology spanned by rational
classes is parallel **if and only if** it is the fiber of an
algebraic subbundle preserved by the full left action of
differential operators. The subbundle is unique as a subsheaf.
On every open, membership of a section is tested on all complex
fibers. This correspondence preserves inclusions and applies to
morphisms and to whole increasing weight filtrations.

1. [Quotients](Quotients.lean) and [Determinant](Determinant.lean)
   use the integral Betti lattice on the quotient. In two integral
   bases the change of coordinates has determinant $\pm1$.
2. [Minors](Minors.lean) removes the sign by taking products of two
   maximal minors of the matrix of periods against the dual frame.
   The products are [holomorphic](Holomorphic.lean) and
   [definable](Simplex.lean) even when the frame has monodromy.
   [Regular](Regular.lean) proves they are regular on the affine chart.
3. On a [principal open](Ratio.lean), Cramer's rule expresses the
   kernel by [regular generators](Vectors.lean) with a retraction.
   The [cover](Tiles.lean) includes all scheme points.
   [Operators](Operators.lean) differentiates the vanishing
   periods and proves invariance under all differential operators.

The rational subspaces are inputs. This construction requires no
algebraic weight data. It does not choose the canonical weights
of an arbitrary singular fiber.
