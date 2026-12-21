# Nearby cycles on a smooth transverse divisor

[Theorem](Theorem.lean) proves the closed certificate
`SharpPeriods.TransverseBetti.verified`. It includes the
[mixed inverse image certificate](../PeriodMixedInverseImage/README.md).
For a smooth flat bundle the transversality hypothesis is `SimpleZeros V g`. At each
complex zero of the regular function $g$ on the smooth affine open $V$,
some algebraic vector field differentiates $g$ to a nonzero value.

## Nearby cycles and the specialization map

[Logarithm](Logarithm.lean) uses the projection $p$ from
$\{(y,w)\mid\exp w=g(y)\}$ to the ambient space. For a map $i$ into
the zero fiber, [Image](Image.lean) computes $i^{-1}Rp_*p^{-1}A$ for
sheaves of complex vector spaces. [Realization](Realization.lean) uses
the specialization map from $i^{-1}A$, induced by the unit and an
injective resolution. [Monodromy](Monodromy.lean) lifts translations by
each $c$ with $\exp c=1$ to this resolution.

The `topological` field concerns a function that is a coordinate near
the image of $i$ and a sheaf with a local finite frame there. The
specialization map is invertible, its distinguished cone vanishes, and
every deck translation acts by the identity. Over a cofinal system of
polydiscs the logarithm space is a product of a half-plane and discs.
The proof calculates the cohomology of constant coefficients there
using the singular resolution, then uses the local frames and stalks.
[Shifts](Shifts.lean) extends the calculation to shifted objects with
the convention $\psi_g[-1]$.

## Algebraic and analytic comparisons

* `pointwise` identifies simple zeros with the smooth effective Cartier
  condition on the actual quotient ring. [SmoothFiber](SmoothFiber.lean)
  splits the conormal sequence using a vector field with $dg=1+cg$.
  [Divisor](Divisor.lean) identifies all complex points of the divisor
  scheme with the analytic zero fiber.
* `bundle` works for every locally free finite type algebraic flat
  bundle $F$. [Analytic](Analytic.lean) identifies
  $\psi_g[-1]\bigl(\mathrm{DR}(F)[d]\bigr)$ with
  $i^{-1}\mathrm{DR}(F)[d-1]$ through the horizontal sheaf. It also
  identifies the stalks with the fibers of the part of
  $\mathrm{Gr}^1_V$ killed by $g$. Constant jets determine the
  comparison uniquely. The grades below one and the nilpotent operator
  at one vanish.
* [Filtrations](Filtrations.lean) tests algebraic membership in each
  given weight or Hodge subbundle on the entire complex zero fiber.
  For the full nearby grade, the coefficient of normal derivative
  order $j$ at graph Hodge index $p$ uses the original index
  $p+j+1$. The weight index is unchanged. The expansion uses a
  chosen normal vector field.
* `pair` compares regular realizations of compatible relative Betti
  systems, including `GeometricGlobal.image`. The map on constant jets
  reads the same period class as the inverse image of the Betti sheaf.
  [Normalized](Normalized.lean) proves commutativity and uniqueness
  for the shifted comparison with the complexified rational system.
* `canonical` applies to the actual pulled-back algebraic pair when
  its relative system is stable. [Products](Products.lean) proves this
  stability after base change of a locally trivial pair. In that case
  `divisor` constructs the comparison from just the original pair and
  the pointwise differential test.

The [algebraic graph comparison](../PeriodSpecializationComparison/README.md)
also treats regular functions with critical zeros. The topological
comparison here requires transversality. Mixed filtrations and
polarizations, when used, are specified data. This result does not
construct the category of mixed Hodge modules or prove nearby-cycle
comparison on a singular zero fiber.
