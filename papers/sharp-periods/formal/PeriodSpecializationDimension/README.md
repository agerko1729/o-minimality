# Polynomial elimination on a cotangent chart

`SharpPeriods.SpecializationDimension.verified : Claims` checks two
algebraic dimension estimates.

* `lower` works over any field. A finite type algebra containing
  an embedded polynomial ring in n variables has Krull dimension
  at least n. We pass to a prime quotient preserving algebraic
  independence, use Noether normalization and transcendence
  degree, and lift prime chains by going up.
* `cotangent` takes a smooth affine chart with n exact differential
  coordinates. Each symbol variable satisfies a nonzero polynomial
  relation over the chart on any closed subset of the cotangent
  space of dimension at most n. The proof uses the injectivity
  of the étale coordinate map and elimination of one variable.

The resulting relations apply directly to the
[order filtration](../PeriodSpecializationHolonomic/README.md).
