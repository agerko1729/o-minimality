# Testing an algebraic connection on curves

The closed statement is `SharpPeriods.CurveTest.verified` in
[Theorem.lean](Theorem.lean). It proves a criterion for the
definability of horizontal branches in the period language of Paper 5.
The input is a matrix one-form $\sum_i Y_i\,du_i$ over a finitely
generated complex algebra $K$.

## What the curve tests say

* [Trait.lean](Trait.lean) quantifies over maps from $K$ to a curve
  **function field** $L$. At a discrete valuation with parameter $t$,
  the operator on rows is $t\,d/dt$ plus right multiplication by
  $\sum_i (t\,du_i/dt)Y_i$. The map need not land in the valuation
  ring $R$. In particular the tests include infinity and limits
  outside the affine chart.
* [Arc.lean](Arc.lean) separates two conditions. `Stable` asks for a
  finitely generated full $R$-lattice invariant under this operator.
  `Monodromy` asks for quasi-unipotence of the right deck matrix of
  an actual invertible fundamental solution on the logarithmic cover
  of each punctured disc. These disc maps take values in the complex
  points of $K$. Each coordinate function is holomorphic on the
  punctured disc and meromorphic and algebraic as a germ at zero.
* [Equivalence.lean](Equivalence.lean) proves that the two conditions
  together are equivalent to `Test`, the existence on each curve of
  a stable full lattice with a rational split annihilator on its
  reduction modulo $t$. One quasi-unipotent solution on some smaller
  disc suffices. Fundamental solutions exist on every test disc.
  [Monodromy.lean](Monodromy.lean) gives an annihilator of degree
  exactly the rank on **every** stable full lattice.

[Normalization.lean](Normalization.lean) realizes these valuation
rings as localizations of finite type normal curves at closed points.
[Uniformizer.lean](Uniformizer.lean) constructs the operator at any
uniformizer. [Local.lean](Local.lean) solves the generator equations
analytically, recovering all algebraic relations by Nakayama's lemma.
[Path.lean](Path.lean) constructs genuine punctured-disc maps from the
field maps. [ArcPlace.lean](ArcPlace.lean) proves the converse by
restricting the valuation on convergent Laurent germs to a finite
extension of the rational function field. The arguments apply also
to constant curves, resonant residues and rank zero.

## How the test enters the period theorem

[Graph.lean](Graph.lean) treats a connected étale sheet, a compatible
map of the input algebra to its function field and a rational flat
system on the sheet. The theorem `equation` gives
`Descent.GraphsOn A P.localMatrix 1`. Every scalar or tuple branch
in this predicate has a graph definable in `Leaves` on the entire
semialgebraic cut. Only the evaluated branch has to be single-valued.
There is no exclusion along the artificial denominators used in
restriction of scalars.

* [Projective.lean](Projective.lean) obtains the projective atlas
  internally. [Axis.lean](Axis.lean) interprets each transverse
  generic valuation over the constants of its Euler derivative.
* [Lifts.lean](Lifts.lean) realizes all conjugates over that valuation
  simultaneously in a complex curve field. A change of scalar
  embedding fixes the finite set of coefficients needed by
  [Presentation.lean](Presentation.lean). No holomorphic assertion is
  transported across a field automorphism.
* [Restriction.lean](Restriction.lean) recovers the ground-field rows
  by independence of embeddings. [Change.lean](Change.lean) treats
  ramification of degree $e$ and the shifts $(q+j)/e$ of the
  annihilator on successive layers. The parameter may differ from a
  pure power by a nonconstant unit.

The graph result is qualitative. This subtree does not price the curve
tests or derive regular singularity or an integral Hodge variation from
the existence of an arbitrary mixed Hodge module. The connection and
its compatibility with the given chart are inputs here.
