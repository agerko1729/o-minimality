# Proper modifications of a family of pairs

`SharpPeriods.BoundaryExcision.verified : Claims` transfers a specified
graded-polarizable system through a proper modification of separated
pairs over the same smooth base. The pairs must be homologically
stable. The marking pulls back exactly and every point of its
complement has a unique preimage. No hypothesis is placed on the
fibers above the marking. The total modification is a continuous
proper map on complex points, for instance the map `Change.ofScheme`
induced by a universally closed scheme morphism.

* `Comparison` proves the integral excision statement for every
  cohomological degree. Algebraic markings have neighborhood
  deformations on the actual fibers. The comparison uses the
  pushforward on singular cycles and the inverse dual on cohomology.
  These maps preserve parallel transport and the full integral
  image, so they identify the rational structures.
* `Theorem` supplies the maps and excision hypotheses from the
  total family. In the chosen common cohomological degree, it
  transports **both** specified filtrations and preserves
  admissibility in both directions on every regular realization.

The internal transfer argument uses
[BoundaryTrace](../PeriodBoundaryTrace/README.md) for the identity
of the base. It also applies to other specified integral Betti
identifications preserving transport. The theorem transports a
given mixed structure and makes no uniqueness assertion for
unrelated filtrations.
