# Complex schemes and algebraic period diagrams

This development starts from Mathlib morphisms of schemes over
`Spec ℂ`. Its main statements are in `SharpPeriods.Schemes`.
`verified` packages the topology, transport and cost theorems.

## Complex points and the topology

A point is a morphism over the ground field. `closedPoints`
agrees with Mathlib's equivalence with closed points for a
scheme locally of finite type. Use `open scoped SharpPeriods.Schemes`
for the complex topology. It is the final topology from affine
test schemes with the topology of pointwise convergence on
their complex characters. It agrees with any system of affine
generator coordinates. `along_embedding` and `closed_embedding`
describe open and closed immersions.

`pullHomeo` identifies the complex points of a scheme fiber
product with the topological fiber product. The proof applies
to arbitrary schemes over the ground field. On compatible
affine neighborhoods, a continuous family on a space `W`
induces morphisms from the spectrum of the ring `C(W,ℂ)`.
The two maps to the base agree because they agree on all
evaluation characters. This gives the local continuous lift.

## Relative Betti classes and transport

`fiber` and `fiberMap` are actual scheme pullbacks. `betti`
uses Mathlib relative singular homology with complex
coefficients on the corresponding complex points. For a
locally finite-type base every complex point is a closed
immersion. `Canonical.iso` is the algebraic fiber isomorphism
for change of base. `Canonical.rebase_eq` proves agreement
of its induced homology map with the topological comparison.
`transport_verified` identifies the transport relations in
both directions along paths, also on singular fibers. Here
transport means equality after inclusion into the pullback
pair over the path. No uniqueness on arbitrary singular
families is asserted.

## Affine diagrams

`finite_type` constructs a finite affine open cover and its
intersection diagram for a separated finite-type morphism
over a finite-type affine base, with any closed relative
subscheme. An affine diagonal or individually affine
intersections also suffice. `Regions.covering` uses the
coordinate rings of the actual intersections, including
those in the relative subscheme, with their maps over the
base ring. The nested maps compose by their universal
properties. `Regions.atlas` identifies these algebraic maps
on complex points with the inclusions in the topological
cover. `Regions.geometry` gives finite sign descriptions.
`local_diagram` works after any affine change of base, and
`Local.travels` compares the endpoint classes with those of
the original scheme fibers.

## Changes of coordinates and graph costs

Without an affine diagonal, `Chart.exists_change` still
describes the entire overlap by finitely many coordinate
fractions on principal open sets. The construction uses a
finite basic open cover and a common denominator on each
member. `Frame.homeo` identifies the resulting glued space
with the original complex points, preserving the projection
and the closed pair. `Frame.bounded` gives a finite budget
for all these data over a semialgebraic base guard.

`chart_periods` takes bounded local forms satisfying the
regularity and cocycle identities, and bounds the graph of
the scalar continuation on the scheme itself. The bound on
the affine data includes their explicit equations and
coordinate fractions. `sharp_cech` gives the sharp filtration
with unscaled branch degree and the format of Theorem 1.1.
The analytic estimate comes from `Witness.integrals_verified`.
The algebraic generation of the cocycles is treated separately
from this topology and graph-cost construction.
