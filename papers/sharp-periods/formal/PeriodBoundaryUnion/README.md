# Descent of relative periods of reducible rational curves

`SharpPeriods.BoundaryUnion.verified : Claims` applies to relative cohomology
in degree one. It uses a proper surjective étale cover of the smooth base.
On the cover the pair is a labeled pinching of moving punctured lines as
in [BoundaryComponents](../PeriodBoundaryComponents/README.md). The
additional input `Covered` identifies the original fibers with affine
point spaces. Each component's polynomial map is finite and birational
onto its image. Their joint kernel consists of nilpotents.

* `Sites` proves that **every** algebraic punctured-line probe of a fiber
  factors through some component. The noninjective probe case uses the
  constant image, and the injective case uses integrality. The enlarged
  pairs agree under the actual pullback homeomorphisms.
* `Agreement` computes both subspaces of
  [BoundaryCanonical](../PeriodBoundaryCanonical/README.md) using the
  moving components. The integer-indexed filtrations agree after
  transfer through relative singular cohomology.
* `Theorem` descends local products and proves sheet independence of
  the filtrations from their intrinsic formulas.
  [BoundaryTrace](../PeriodBoundaryTrace/README.md) supplies a
  graded-polarizable variation and both meromorphic-disc conditions
  for every regular realization downstairs.

The existence and spreading of the algebraic normalization are separate
from this descent statement.
