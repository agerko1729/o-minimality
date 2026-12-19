# Comparison of smooth embeddings

Import `PeriodFormalSmooth`. The main namespace is
`SharpPeriods.FormalSmooth`.

* `poincare` is the relative formal Poincaré lemma for a surjection
  from a polynomial algebra to a formally smooth algebra. Complete
  the relative forms at an arbitrary ideal in the target and its
  inverse image in the source. Restriction is then surjective in
  every degree with acyclic kernel.
* `Columns.bijective` passes such a comparison on the columns to
  an isomorphism on total cohomology.
* `restrict` compares the polynomial diagram with the smooth
  ambient diagram. `identify` allows the target to be a
  diagram of singular coordinate algebras.
* `SharpPeriods.AlgebraicPairs.Covering.singularComparison` gives
  the canonical cohomology equivalence using the quotient rings.
  `Covering.Atlas.singular_period` proves that it preserves
  every ordinary relative period.
* `verified` collects the local lemma, the total comparison and
  the intrinsic graph theorem.

## Proof

Formal smoothness gives a section modulo the square of the
kernel of the surjection. Lift the resulting substitution to
the polynomial ring. It preserves the quotient and sends the
kernel into its square. After r iterations the image of the
kernel lies in its (r+1)st power.

Differentiation loses at most one order. The iterated pullback
modulo order r therefore factors through forms on the quotient.
On the kernel of restriction the rth iterate vanishes to order r.

Interpolate between the substitution and the identity. The
integrated contraction takes values in the kernel because its
projection comes from a constant homotopy. On each closed form,
the sum of the contractions over successive iterates stabilizes
at every order and gives a primitive in the kernel. In degree
zero the closed kernel is trivial.

Remove successive columns from the bottom of the total complex.
The correction remains in the kernel and has the required total
degree. The local sections need not commute with restrictions.

The comparison concerns algebraic completed complexes on a fixed
cover. Integration into the dual of Betti homology is a separate
construction.
