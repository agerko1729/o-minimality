# Reconstructing both filtrations on a smooth stratum

[The closed statement](Theorem.lean) is `MixedFlags.verified`. For a
relative Betti system prescribe a rational increasing flag $W$, a
decreasing complex flag $F$ and pure Hodge structures on the weight
quotients. Require graded polarizations and their flatness. The
Hodge steps on a quotient are defined by taking the image of
$W_i\cap F^p$ in $W_i/W_{i-1}$.

[The criterion](Criterion.lean) is necessary and sufficient on
**every** regular perverse realization, including the canonical one.

* The weight subspaces must be parallel.
* In local algebraic bundle frames, the Hodge subspaces must have
  [holomorphic, definable projective coordinates](../PeriodHodgeFlags/README.md).
  In horizontal frames they must satisfy Griffiths transversality.

No algebraic filtration, constant intersection rank, joint local
splitting or affine lifting hypothesis is needed. The resulting
filtered left differential module realizes the **specified**
polarizations as well as the subspaces. The criterion does not
construct canonical Betti Hodge data for arbitrary varieties.

## Why the steps on the quotients are algebraic

1. Nonvanishing minors show [upper semicontinuity](Semicontinuity.lean)
   of $\dim(W_i\cap F^p)$ in the Zariski topology on complex points.
   On a graded piece, opposite steps at complementary indices have
   [dimensions adding to the total dimension](Dimension.lean).
2. [Rank-nullity](Growth.lean) computes the increase of each
   intersection dimension from its dimension on the preceding
   weight. The sum for complementary indices is locally constant
   by induction. Neither summand can jump up nearby, so
   [both ranks are locally constant](Constancy.lean).
3. [Lifting vectors](Intersection.lean) gives split subbundles.
   [Clearing denominators](Affine.lean) gives the induced sum of
   sections on every affine open. [Assembly](Assembly.lean) produces
   the filtered left action and the graded Hodge structures.

For indexed rational data, [a rational morphism has a unique strict
algebraic lift](Lift.lean) exactly when it preserves the two
families of Betti subspaces. This includes strictness on
[scheme stalks and affine sections](../PeriodMixedStalks/README.md).
