# Freeness on the boundary of a curve

[Theorem](Theorem.lean) proves `SharpPeriods.BoundaryFlag.verified`.
This is the local linear algebra of the freeness condition in
[Saito, Remarks 3.2(ii)–(iv)](https://arxiv.org/pdf/1307.2140).
The lattice is given here. Its analytic construction is a separate
step.

Let \(R\) be a discrete valuation ring with fraction field \(K\) and
residue field \(k\). For each subspace \(L\subseteq K^r\),
`lattice R L` is \(L\cap R^r\). Its quotient in \(R^r\) is free and its
generic fiber is \(L\). These two properties characterize it uniquely.
`Place.limit` is its image under reduction to \(k^r\).

For bounded exhaustive decreasing Hodge steps \(F^p\) and increasing
weight steps \(W_i\), `C1` means freeness of every
\(\operatorname{Gr}_F^p\operatorname{Gr}^W_i\) on the extended lattice.
`criteria` proves the following equivalent tests.

* Every intersection \(F^p\cap W_i\) has the same dimension in the
  generic fiber as the intersection of the two limits.
* Specialization commutes with all these intersections.
* Every sum of extended steps is saturated.
* Each weight step admits an integral projection preserving all Hodge steps.
* A single integral basis is adapted to both filtrations.

[Grades](Grades.lean) uses induction through the successive quotients.
[Reduction](Reduction.lean) and [Fraction](Fraction.lean) compare
dimensions by evaluating bases. [Bases](Bases.lean) constructs a
simultaneous basis by successive complements inside the intersections.
[Ramification](Ramification.lean) and [Comparison](Comparison.lean)
prove invariance under a local change of discrete valuation rings
with the same residue field and under an invertible integral change
of frame.

The test always succeeds for a single weight or a splitting by
regular projections preserving the Hodge steps. For two complementary
generic subspaces, `extension_iff` tests whether the projection
along one onto the other preserves the integral lattice. In rank two
take the weight line \((1,0)\) and Hodge line \((a,1)\). Then `graph_iff`
says precisely \(a\in R\). A pole gives a failure even though each
line extends individually. This example concerns filtrations alone.
