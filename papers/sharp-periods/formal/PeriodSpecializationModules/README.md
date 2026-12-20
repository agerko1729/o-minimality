# Algebraic pullbacks through nearby cycles

The entry point is `SharpPeriods.SpecializationModules.verified : Claims`.
On a smooth complex affine chart, `Differential` is a module with a flat
action of algebraic vector fields. `Change` gives tensor base change and
transports the connection as a one-form. `Model` records its matrix in
a finite free basis. The `model` construction uses the actual covariant
derivatives of that basis and an exact differential coframe.

## Hypersurfaces

For an equation `g` with a normal derivative `d(g)=1`,
`Specializable` uses a rational filtration on the graph module and
the compatibility and strictness on weight quotients from
[PeriodSpecialization](../PeriodSpecialization/README.md).
`Identification` specifies the underlying object of unipotent nearby
cycles by the kernel of `g` on the graph grade, with its tangential
action. This is the supported-module convention for left differential
modules. It does not assume that this object is ordinary pullback.

On a module finite over the affine coordinate ring,
[PeriodSpecializationSmooth](../PeriodSpecializationSmooth/README.md)
computes the kernel explicitly. `Identification.change` proves tensor
base change and horizontality, using a lift of every vector field on
the divisor that kills the equation. `Slice.pullback` therefore
identifies unipotent nearby cycles with ordinary restriction in this
case.

## The class and the finite test

`Operations C` asks for membership in a class of differential modules
after a smooth external product, restriction to a principal open and
unipotent nearby cycles on a smooth principal hypersurface. On a
smooth affine chart with `k` exact coordinates, `Operations.pullback`
deduces closure under every map from a smooth complex affine variety
into that chart. It uses the
[graph factorization](../PeriodSpecializationEtale/README.md)
and transitivity of tensor base change. The source module need only
be finite over the coordinate ring. The map need not be dominant.

For a single free object, `Admitted C P k` only requires the external
product followed by `k` cuts and one principal restriction.
`Admitted.models` obtains a member of the class with the pulled-back
one-forms in a free basis. The result can be used without a universal
category.

The operations are an algebraic fragment of the mixed Hodge module
requirements in [Saito, *Mixed Hodge Modules*, §§4.1–4.2](https://ems.press/journals/prims/articles/3552).
No polarization, perverse sheaf, or comparison with a geometric
direct image is constructed here. Specialization of an extension
across a boundary is a separate requirement.
