# Smooth strata in an algebraic specialization category

`SharpPeriods.SpecializationCategory.verified : Claims` is the main
entry point. It applies to every object of an abelian category with
the affine operations below. The object on the ambient affine
variety may be singular. On any smooth stratum where its restriction
is a connection on a locally free sheaf of finite type, the result
gives regular singularity with rational exponents, including at
infinity, and definability of horizontally continued period relations.

## Exact inputs

`Family` assigns a `Realization` to each smooth complex affine
coordinate ring. This consists of an abelian category, an additive
functor to modules preserving finite limits and colimits, and a
flat algebraic action of vector fields respected by the arrows.
`Operations` requires the following data.

1. Each object has fixed coherent order and finite weight filtrations.
2. The external product with a smooth affine factor and restriction
   to a principal open give objects with the corresponding algebraic
   tensor pullbacks.
3. Along a smooth principal equation with a normal derivative,
   `Diagram` provides a rational graph V-filtration compatible
   with those fixed filtrations. It identifies the two supported
   unipotent grades with the differential modules of objects on
   the hypersurface. The variation map is an arrow of the category.
4. An object on a punctured smooth affine curve with an étale
   parameter extends algebraically to the curve. Its specialization
   at the missing divisor follows from the preceding requirement.

These are the differential-module operations of the original
definition and basic properties in
[Saito, *Mixed Hodge Modules*, introduction, §§3.27 and 4.1–4.2](https://ems.press/journals/prims/articles/3552).
For the left-module convention and the Tate twist on the target
of variation see
[Saito, *A young person's guide to mixed Hodge modules*, (2.1.9) and §B.6](https://arxiv.org/pdf/1605.00435).
The filtrations, variation arrow, functor to modules and its exactness
are data of the category. No curve test, logarithmic lattice, monodromy
condition on a stratum, or general inverse-image operation is a field.

## Consequences

* `Realization.ker` and `Realization.coker` use exactness of the
  functor. `Diagram.restriction` and `Diagram.supportedPart`
  compute the actual differential modules, by
  [the variation sequence](../PeriodSpecializationExact/README.md).
* `Operations.pullback` gives tensor pullback along every affine
  map into an exact coordinate chart. It uses the graph
  factorization and imposes no finiteness on the ambient module.
* `Stratum` permits horizontal isomorphisms, arbitrary such
  pullbacks and taking the sections killed by a smooth principal
  equation. `Stratum.realized` proves membership in the essential
  image of the realization for every finite iteration.
* `Supported` requires this origin for the **actual affine
  differential modules** on a Zariski cover of a smooth scheme.
  `Supported.rational` gives the intrinsic algebraic curve test.
  `Supported.assemble` and `Supported.graph` apply the
  [scheme continuation theorem](../PeriodSpecializationBundle/README.md).

This is a sufficient common fragment. It omits the perverse,
polarization and Hodge-theoretic data of Saito's full category.
Constructing a realization for a given geometric direct image
and identifying its horizontal sections with the required geometric
pairing are separate obligations. `Stratum` does not assert
commutation of arbitrary derived direct and inverse images.
