# Projective cohomology in each twist

Let $A$ be a Noetherian commutative ring and $M$ a module over
its polynomial ring in finitely many variables. Suppose the
integer degree pieces of $M$ have a finite set of homogeneous
generators. [`SharpPeriods.Coherent.Pieces.projective`](Projective.lean)
proves finite generation over $A$ of the cohomology of the
unaugmented Čech complex at each integer twist $c$.

For a nonempty set $S$ of coordinates, the module on the
intersection is made of fractions with denominator
$(\prod_{i\in S} X_i)^k$ and numerator of degree $c+k|S|$.
The complex uses the ordered [Čech incidence matrix](../PeriodKoszul/Index.lean).
Its cohomology is the image of the kernel in the quotient by the
range. All Čech degrees are included.

* [Sections](Sections.lean) and [Rows](Rows.lean) keep the degree
  when clearing denominators and killing localization torsion.
* [Elimination](Elimination.lean) and [Normal](Normal.lean) use
  monomial division to remove exact terms from a free cocycle.
  The remainder vanishes outside the full intersection, and every
  Laurent exponent there is negative. For generator degrees $d_j$,
  any $t\ge\max(0,\max_j(d_j-c))$ suffices as a common denominator
  exponent in [Free](Free.lean).
* [Syzygies](Syzygies.lean) proves finite homogeneous generation
  of the relations. [Presentation](Presentation.lean) preserves
  the presentation on each intersection. [Shifting](Shifting.lean)
  reduces the finiteness assertion to free twists in finitely many
  steps. It requires no finite free resolution of the module.
* [Augmentation](Augmentation.lean) shows that removing the
  augmentation adds at most the image of a single finite piece.
