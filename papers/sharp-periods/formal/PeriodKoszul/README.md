# Affine gluing for completed modules

Let $R$ be a commutative ring, $I$ an ideal, $M$ an $R$-module,
and $p_i$ a finite ordered family of elements of $R$. If the
principal opens cover the closed set $V(I)$, then
`SharpPeriods.Koszul.completed_affine` proves exactness of the
augmented Čech complex whose entry at $S$ is the $I$-adic completion of

$$
M\left[1/\prod_{i\in S}p_i\right].
$$

The empty set is the augmentation. The differential is the alternating
sum of completed restrictions to smaller opens. The theorem requires
neither finite generation of $M$ nor Noetherianity of $R$.

* [Clearing](Clearing.lean) lifts a cocycle to an actual Koszul
  cocycle, raising denominators once more to kill any torsion.
* [Vanishing](Vanishing.lean) uses contraction and a partition of
  unity modulo a power of $I$. It also gives exactness of the
  ordinary augmented complex for a cover of $\operatorname{Spec}R$.
* [Quotient](Quotient.lean) and [Layers](Layers.lean) identify
  reductions of a localization with localizations of reductions.
  [Tower](Tower.lean) corrects successive primitives by boundaries to
  make them compatible. [Exact](Exact.lean) assembles those primitives
  in Mathlib's `AdicCompletion`.
* [Index](Index.lean) constructs the unaugmented Čech index and
  identifies the boundary in the algebraic diagram with the usual
  sum over omitted vertices.
