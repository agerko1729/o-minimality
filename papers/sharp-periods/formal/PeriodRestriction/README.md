# The Zariski module of relative algebraic classes

For a separated finite-type family of complex schemes with
a closed marking, `SharpPeriods.LocalPeriods.LocalClass.modules`
is a Mathlib sheaf of modules over the base's actual
structure sheaf. Its underlying sheaf of sets is precisely
`LocalClass.sheaf` in `PeriodLocalPeriods`.
The base can be nonaffine and nonseparated. It is
locally of finite type. All statements allow arbitrary
closed subschemes, including singular and nonreduced ones.
`LocalClass.module_verified` gathers the language
equivalences, functoriality, germ criterion, specialization
law and simultaneous estimates.

## Restriction

`Reindex.natural` proves that the formal-smooth comparison
commutes with a change of coefficient rings.
`Reindex.square` proves that simultaneous refinements of
two diagrams preserve the pullback on intrinsic
cohomology. The index map may identify charts.
`Reindex.independent` compares arbitrary changes of the
two affine covers by taking unions and restricting
to the retained subcovers. On schemes the map of
total spaces over the parameter change determines this
pullback.

`Patch.Map.pull` acts on the completed relative
Čech–de Rham class through any regular map of affine
parameter schemes over the base. Either family diagram
may be chosen independently. `pull_comp` and `pull_id`
prove functoriality as semilinear maps of the underlying
cohomologies.

## Germs

`LocalClass.same_iff` says that two representatives
give the same germ precisely when their restrictions
are equal in the intrinsic cohomology of a single
affine neighborhood. The point can be nonclosed.
The finite sets of representatives needed to define
any algebraic operation can be put on a single chart.
Even though the diagrams range over rings in a fixed
universe, `germSmall` and `sectionSmall` prove that the
stalks and sections themselves admit models in that
universe.

`LocalClass.algebraic_gluing_iff` identifies agreement
of the classes on affine neighborhoods of common
complex points with existence of a unique section on
the union of the scheme opens. `LocalClass.generated_eq`
therefore identifies the two nonaffine generator
languages **with identical format and degree labels**.

## The universal property

`LocalClass.Universal.bijective` identifies maps from the
underlying sheaf to any Zariski sheaf of sets with
families of maps on the affine relative cohomologies
commuting with restriction. This proves the universal
property of sheafification on the affine basis.
`Universal.Family.lift` constructs the global value by
gluing over an arbitrary open.

## Modules and periods

`LocalClass.underlying` identifies the sheaf of sets
obtained by forgetting the module structure.
For any scheme open `V` the regular functions in
`Γ(S, V)` act on these same sections. Restriction
is semilinear with respect to restriction of
regular functions.
`LocalClass.linear_value` gives the specialization law
for every complex point of the open and every relative
Betti class. Equivalently, `LocalClass.evaluate` is a
semilinear map of the algebraic sections to the dual
of ordinary complex Betti homology of the categorical
fiber. It uses the ring map evaluating regular functions
at the point.

`LocalClass.module_generator` and
`LocalClass.module_estimates` apply the results of
`PeriodLocalPeriods` to arbitrary sections of this sheaf. These constructions establish
the algebraic module structure and functoriality of
representatives on affine neighborhoods. They do
not assert local freeness or identify the sheaf
with a derived direct image or a smooth mixed Hodge
module of the manuscript. See the
[description of the period languages](../PeriodLocalPeriods/README.md)
for the continuation hypothesis and degree conventions.
