# Algebraization of projective coordinates

[Theorem.lean](Theorem.lean) proves `HodgeCoordinates.verified`.
Let a smooth complex affine scheme have étale coordinates. Let
$p_i$ be finitely many coordinates, up to a common nonzero factor
at each complex point. Assume there are local holomorphic lifts
and each ratio $p_i/p_j$ has a definable graph in the auxiliary
structure for periods, with value zero when $p_j=0$.

At every point $x$ and for each $j$ with $p_j(x)\ne 0$,
[Regular](Regular.lean) supplies regular functions $b_i$ on the
whole affine chart such that $b_j(x)\ne 0$ and $b_i p_k=b_k p_i$
everywhere. For projective points, this gives regular coordinates
on a Zariski neighborhood of $x$. No assumption of an algebraic
pole set, global lift or flatness enters the proof.

* A definable meromorphic function on a punctured complex line
  has only [finitely many discontinuities](Poles.lean). Clearing
  the exceptional values gives a polynomial identity.
* [Interpolation](Lines.lean) on countably many slices gives a
  generic identity in several variables, allowing discontinuities
  at the poles. [Étale interpolation](Sheets.lean) and
  [continuation](Column.lean) compare the homogeneous coordinates.
* [Orders of vanishing](Detection.lean) agree with powers of the
  maximal ideal. [Taylor polynomials](Expansion.lean) and
  [Krull intersection](Krull.lean) prove that a local holomorphic
  division of algebraic functions gives a [regular division](Division.lean)
  in the algebraic local ring. This removes the indeterminacy at
  the chosen point.
