# An algebraic certificate for simultaneous normalization

`SharpPeriods.BoundaryAtlas.verified : Claims` gives the intrinsic mixed
variation in relative degree one on a smooth base change of an affine
pair. The input includes a proper surjective étale cover on which the
normalization is described by the algebraic `Data`.

* `Branches` uses finite maps from moving marked punctured lines.
  Their joint kernel is nil, so every complex point is covered.
  Each conductor vanishes on all other components. On its own
  component its zeros are exactly the marked sections. Relations on
  the labels remain constant by unit tests.
* `Pinching` proves that these tests detect all actual identifications
  and the given relative subset. It builds a proper surjective
  topological pinching with the specified labeled relations.
* `Theorem` identifies the intersection of the specialized kernels
  with the geometric reduced fiber ideal. Finite generation and the
  conductor give finiteness and birationality onto each closed image
  after specialization. [BoundaryUnion](../PeriodBoundaryUnion/README.md)
  then descends the cohomology, its two filtrations, and both
  meromorphic-disc conditions.

`Ready` records the local topological products, the mixed variation,
and its agreement with the intrinsic subspaces on the actual reduced
fibers. The statement has algebraic certificate hypotheses on the
finite cover.
