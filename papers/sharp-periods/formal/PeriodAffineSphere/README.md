# Scheme periods and semialgebraic integration

`SharpPeriods.AlgSphere.verified` collects the realization of
smooth affine sphere periods and the converse for the intrinsic
periods on closed scheme pairs from `PeriodSchemePeriods`.

For any real language assignment `L`, `period_language J L`
identifies two conditions.

* Every graph in `Schemes.Generated J` is first-order definable
  with real parameters in `L`.
* Every real semialgebraic integral, together with its absolute
  convergence locus, is definable in `L`.

`same_sets` and `same_projective` compare the definable sets
with those of the integral language and the smooth projective
cyclic-cover language. `scheme_filtration J` proves
`FullConclusion (Schemes.Generated J)`, including every
estimate of `Realized.Conclusion`. In that very filtration a
scheme-period graph of template size `N`, branch degree `D`
and total incidence dimension `b+a+r` has degree `D` and
format `max (K N) (b+a+r)`. Both `periodFormat` and
`Counts.upper 582` work for `K`. With no extra quantified
variables the maximum is `K N`. The polynomial zero-set
component bound uses the same exponent function across all
generators. The first-order equivalences do not require a
computable choice of generator labels.

## The converse

Take the relative complex quadric `Σ yᵢ² = 1` over a polynomial
parameter ring. On the open locus where all the polynomial
denominators `Dⱼ` are nonzero adjoin inverse square roots
`zⱼ² Dⱼ = 1`. `smooth_family` gives smoothness of the actual
morphism of schemes. The marked scheme is empty. On the open
complex parameter set where each denominator has positive real
part everywhere on the compact real sphere, the orthants lift
continuously, using the roots with positive real part.

The regular algebraic form is the polynomial weight times the
wedge of `d(yᵢ²)` for the coordinates after the first. To prove
closedness in the Kähler complex, `initial` uses the quadric
relation at a different slot, so the proof works on the equator
without inverting a coordinate. The inverse-square-root relation
then eliminates the differential of each new generator.

`Single.identify` applies to an arbitrary closed subscheme
of a smooth affine scheme. It identifies the ambient completed
Čech–de Rham cohomology with the intrinsic cohomology of the
actual affine scheme diagram. `Single.pairing` preserves the
corresponding ordinary integration functionals.

`betti_period` evaluates the intrinsic class at an explicit
ordinary singular homology class of the categorical fiber.
The chart calculation uses the almost-everywhere analytic
germs of the tame singular simplices. At interior points the
differentials of the squared coordinates give the identity
matrix. The derivative can be unbounded at the faces. The
orthant boundaries cancel with integral orientation signs.
`betti_travels` proves endpoint agreement on pullbacks along
all paths in the branch. `Single.models` gives finite Hardt
trivializations of affine pairs, and `travels_iff` identifies
the unique transported class in any such product.
`presentation` and `graph_eq` give exactly the two real
coordinates of the holomorphic complex period. This permits
application of the volume converse in `PeriodSphere`.

## Interpretation

The theorem is for intrinsic relative Hartshorne–de Rham
classes on finite affine intersection diagrams and actual
singular homology. It does not construct Saito's smooth mixed
Hodge module on a stratum, identify arbitrary algebraic sections
of its underlying flat bundle with these classes, or prove
regular singularity and quasi-unipotence for arbitrary families.
Equality of the resulting first-order definable sets with the
projective language does not give those comparison theorems.
