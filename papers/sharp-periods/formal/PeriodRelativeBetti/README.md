# Relative Betti cohomology on a stratum

Import `PeriodRelativeBetti` for `SharpPeriods.RelativeBetti.verified`.
Its type `Claims` in `Result.lean` specifies the coefficient,
finiteness, local system, endpoint and comparison assertions.

## Spaces, coefficients and paths

The pair in a scheme fiber is the analytic complex point space of the
scheme-theoretic fiber, relative to the image of the corresponding
fiber of the closed immersion. `Schemes.betti` uses Mathlib's
relative singular homology with complex coefficients. The integral
functor uses the same pair and the coefficient module ℤ. A class
travels along a path precisely when its two endpoint images in the
relative homology of the path pullback are equal.

- `change` identifies complex singular homology with scalar extension
  of the integral functor. The proof passes through the relative
  cokernel complex. Flatness then gives the isomorphism on homology.
- `cohom` is cohomology of the dual of the corresponding singular
  chain complex. `identify` gives the natural Kronecker isomorphism
  over ℂ. `Kronecker.eval` computes it on cycles and cocycles.
- `include_eval` characterizes change of coefficients in cohomology
  by evaluation on integral homology. `cohomology_lattice` identifies
  its image with the functionals integral on integral cycles.
  `torsion_kernel` identifies its kernel with torsion when integral
  homology in the preceding degree is finitely generated.
- `Principal.submodule_free` handles the infinite rank of singular
  chains. Well-ordered elimination gives a basis over any principal
  ideal domain. `Principal.multiple` extends a nonzero multiple of
  the identity across a finitely generated quotient.

## Finiteness and local products

`finite_fibers` proves finite generation in every degree for a finite-type
complex source and a closed subscheme. Neither smoothness nor separatedness
is needed. Compactness of the underlying scheme means quasi-compactness in
the Zariski topology. The proof uses integral subdivision, an open-cover
argument with the common boundary on the overlap, and a finite cover of
the barycentric subdivision by stars. A finite affine open cover reduces
the nonaffine case to semialgebraic sets, including all multiple
intersections. The relative homology sequence finishes the proof.

`contracts_scheme` proves local contractibility of the analytic point
space of any scheme locally of finite type over ℂ. The local system
statement assumes that the family of pairs is topologically locally
trivial over the stratum. `Family.Trivializes` asks for jointly continuous
products with continuous inverse. The flat germs are defined by pairing
with classes transported along paths. Their definition makes no choice
of local products. `Family.carries_iff` identifies parallelism in the
dual system with equality in the homology of the pullback along the path.
`Family.endpoint` gives the unique lift when the endpoints are identified.

## Comparison with the algebraic connection

`Family.cohomologySheaf` identifies the cohomology of the degreewise
sheafified relative singular cochain complex on analytic base neighborhoods
with the sheaf of flat classes. `Family.representative` computes the map
on neighborhood representatives by restriction to the fiber.

For a smooth stratum and a locally free algebraic connection of finite
type, `fromDerived` takes a shifted derived comparison with the analytic
de Rham complex. `local_image` describes the resulting map on representatives.
`dual`, `eval_class` and `parallel_iff` identify every actual complex
relative homology class, the value of each algebraic section on it, and
horizontal transport in both directions. `realizable_iff` gives the
converse by the analytic resolution. These results use the de Rham
comparison as input. They do not construct a mixed Hodge module or
deduce local triviality of a pair on a prescribed stratum.
