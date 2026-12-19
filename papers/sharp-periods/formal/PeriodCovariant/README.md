# Periods of a closed scheme pair on a smooth base

Import `PeriodCovariant`. The combined theorem is
`SharpPeriods.Variation.Covariant.verified : Claims`.
Its geometric and finiteness hypotheses are quantified
inside the statement. The other names below are relative
to `SharpPeriods.Variation.Covariant`.

## From a class to a period function

1. Choose a finite affine cover of the scheme pair over
   a finite-type affine complex base with coordinate
   ring `K`. The morphism is separated and locally
   of finite type and the relative locus is a closed
   immersion. Use the formal relative de Rham cohomology
   of the intersection diagram in any degree. The
   cycle side uses ordinary relative singular homology
   of the actual complex scheme fibers with complex
   coefficients.
2. Choose a finitely generated `Subsystem` of classes
   stable under the Gauss–Manin actions of the complex
   derivations of `K`. Use `whole` if the relative
   cohomology module is finite. By `contains`, it also
   suffices to know that the designated class has finite
   orbit. The subsystem need not come with a basis.
3. Around each used base point take a smooth base and
   a local topological product of pairs. The coordinate
   patches are derived in `PeriodSmoothBase`. The
   periods of a parallel Betti section satisfy the
   covariant derivative identity by `Subsystem.solves`.
   For an arbitrary path, `Subsystem.corresponds`
   identifies the resulting horizontal dual functional
   at each time with evaluation on the moving cycle.
   `Square.transport_eq` proves homotopy invariance.
4. Prescribe an initial cycle in each labeled path
   component of the parameter-and-slot domain. Require
   the scalar germ to return to itself after each based
   loop. By `Subsystem.monodromy`, this is equivalent
   to path independence of the scalar germ at every
   reachable endpoint. The cycle and other periods can
   have monodromy. `Subsystem.price_from_loops`
   constructs the value function and bounds its
   graph in Ψ without taking a value graph as input.
   `Subsystem.nullhomotopic` handles domains where
   the relevant loops contract.

The price is also available as `Subsystem.estimate`
when the designated scalar values are given.
`Subsystem.initial_iff` connects this condition to
the continuation of actual Betti periods. Write
`a = E.base.dim`, `b` for the parameter dimension,
`j` for the number of auxiliary variables in the
quantified domain description, and `P` for its tests.
With `T = Counts.upper 582 (max (b+a+2) (A.size p E z))`,
the projected graph has Ψ format `T` and degree

```
(T+3) * (testBudget P + T + 2)^cadExponent (b+a+j).
```

The graph is also definable in every structure containing
the semialgebraic integral graphs. To obtain the sharp
format and degree and the bound on zeros, apply
`AlgSphere.Bounds` in
[`LocalPeriods.FullConclusion`](../PeriodLocalPeriods/README.md)
to the presentation `Subsystem.parameterized`.

## Comparison, relations and scalar germs

`comparison` constructs the semilinear functional on
all relative classes associated to each Betti class.
It is complex-linear in the Betti class. `canonical`
identifies the systems on unrelated affine covers,
preserving the connection and period values.
`Isomorphism.continuation_iff` transports arbitrary
horizontal dual germs across this identification.

On generators of a finite module there is a system
of analytic linear equations. The corresponding
matrices need not have zero curvature. The algebraic
relations among the generators also form a finite
module. Their evaluations on any one-coordinate
solution satisfy a companion system by the Leibniz
rule. Invertibility for each one-coordinate equation
preserves the vanishing of all these relations in
both directions. The resulting maps identify the
actual semilinear dual spaces and transport every
existing horizontal section. See `duality` and
`Subsystem.conjugate`.

`Subsystem.comparison_iff` propagates injectivity
and surjectivity separately along regular paths.
`Subsystem.arbitrary` allows arbitrary initial dual
functionals if comparison is onto at a single point
of each component. For actual initial cycles this
extra hypothesis is unnecessary.

`Subsystem.finite_germ` proves that a single finite
list of iterated derivatives of the designated class
tests equality of its scalar period germs at every
suitable point. The proof uses the smallest stable
submodule containing that class. It does not give a
numerical bound for this list or decide equality of
period constants.

## Scope

The results apply to the intrinsic formal de Rham
model. They do not prove finite generation of every
relative cohomology module, perfectness of comparison
on one fiber, general existence of strata with local
products or identification with the geometric mixed
Hodge module.
