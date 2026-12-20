# Smooth affine resolutions of relative singular homology

`SharpPeriods.Hyperdescent.Pair.verified : Claims` applies to any
finite-type complex scheme X and any closed immersion Y → X. At any
prescribed finite height N it constructs two compatible augmented
simplicial resolutions. Every positive term is affine and smooth
over the ground field. The relative diagram computes the relative
singular homology of the pair of complex point spaces in every degree
k with k + 2 ≤ N. Neither reducedness nor separatedness is required.

## What the maps do

`Pair.shape N` has 2N nodes. An ambient term with j + 1 vertices
belongs to column j. The corresponding term resolving Y belongs to
column j + 1. The latter has the opposite face differential and maps
to the ambient term with coefficient one. `Pair.Ladder.cancellation`
proves cancellation as an identity on individual scheme morphisms.

`Pair.resolution` works for any bounded pair of truncated hypercovers
with the convergent-sequence lifting property and an embedding on
complex points at level zero. Its comparison sends a homogeneous
cycle of degree k to the image of its column-zero k-chain. The
statement `Pair.Resolves` proves that this is a relative cycle, that
the map kills total boundaries, that its kernel consists of total
boundaries, and that it reaches every relative singular class.
`Resolves.classes` works with the existing quotient of diagram
cycles. `Resolves.linear` gives the linear equivalence with the
corresponding quotient module. `Resolves.linear_apply` relates them.

`Base.resolution` gives comparison after algebraic base change between
finite-type schemes. `Frame.classes` and `Frame.linear` work on
individual scheme-theoretic fibers. A frame identifies the coordinate
system on each node and must include every point over the parameters
in use. `Pair.canonical` supplies the identity frame.

## Dependencies and scope

The [coskeleton proof](../PeriodRelativeBettiHyper/README.md) supplies
the two absolute comparisons. `PeriodRelativeBettiCone` handles
mapping cones and the relative singular homology of an embedded pair.
`PeriodRelativeBettiLadder` implements the common diagram shape.
Finite truncation preserves cycles and their possible fillings in the
stated range.

The smoothness assertion concerns the resolved terms over ℂ. Their
maps to a parameter space can have singular fibers. This comparison
is on the Betti side and does not itself identify algebraic de Rham
or filtered D-module realizations.
