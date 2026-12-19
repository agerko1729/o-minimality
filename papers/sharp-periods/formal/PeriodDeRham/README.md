# Algebraic differential forms and their completions

Import `PeriodDeRham`. All declarations are in
`SharpPeriods.DeRham`. The algebraic results hold over arbitrary
commutative rings.

* `exterior K A n` identifies `Omega K A n` with the nth exterior
  power of Mathlib's Kähler differentials of A over K.
  `exterior_symbol` computes the image of a wedge of differentials.
* `d_term`, `leibniz` and `d_squared` characterize exterior
  differentiation. `pull_d` proves naturality.
* `completedExterior` identifies the completion of this model with
  the adic completion of the same exterior power.
* `d_lift` computes the completed differential modulo the rth power
  of the ideal from any representative modulo the next power.
  `pull_lift` computes a pullback without losing an order.
  `differentiate_squared` and `commute` give the complex identity
  and naturality after completion.
* `verified` assembles the principal results.

## Construction

In `Pullback`, degree n is the quotient of the free A-module on
n-tuples by alternation and the derivation identities in each
position. The symbol of a tuple denotes the wedge of the
differentials of its entries. Differentiation of a term puts its
coefficient at the front of the tuple.

In `Exterior`, insertion of the differential of a ring element
factors through the universal derivation. Iterated insertion of
Kähler differentials gives an alternating map. Its factorization
through the exterior power inverts the map on symbols. This
argument also works over rings of positive characteristic.

`Completion` extends any additive operator that loses a bounded
number of ideal powers. Exterior differentiation loses at most
one by the Leibniz rule. The proof uses finite representatives
of the compatible reductions in `AdicCompletion`. The ideal
need not be finitely generated.