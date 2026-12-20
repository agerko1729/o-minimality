# Graded cohomology of filtered complexes

The entry point is [`SharpPeriods.PureGraded.verified`](../PeriodPureGraded.lean).
The complex may be infinite dimensional. Strictness means that each homogeneous
boundary lying in a given filtration step has a primitive in that same step.

* [Cycles](Cycles.lean) and [Boundaries](Boundaries.lean) present the cohomology of a graded
  step by degree-`k` vectors closed modulo the next step and by their boundary relation.
* [Edge](Edge.lean) constructs the canonical linear equivalence from the associated graded
  of cohomology to this first page. Its value on every filtered cycle is specified.
* [Row](Row.lean) and [Comparison](Comparison.lean) identify the first page for a diagram
  of ordinary Kähler complexes with horizontal cohomology in form degree `n`
  and diagram degree `k - n`. The comparison simply reads form degree `n` of a
  closed representative.
* [Dimensions](Dimensions.lean) deduces finite dimensionality from finite dimensional
  rows and sums the dimensions of those rows in each total degree.

The comparison is canonical. The complement chosen for the dimension argument
does not enter it. Proving strictness for the diagram is a separate step.
