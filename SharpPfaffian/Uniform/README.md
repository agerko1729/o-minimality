# A uniform sharp expansion criterion

[Main Lean theorem](../Uniform.lean) · [Explicit bounds](Criterion.lean) · [Pfaffian proof guide](../../docs/SharpPfaffian.md) · [Paper, §§6–10](../../papers/sharp-ln/paper.pdf)

When the criterion is used repeatedly, each step needs bounds from
the preceding step. **Which formats must be checked?**
`SharpLN.Uniform.criterion_verified` proves that the largest format
needed can be bounded before the degree exponent, graph blocks or
generators are chosen.

## Hypotheses

Let $U$ be a monotone bound on format and $H$ a monotone degree
exponent. An application must establish three estimates.

1. [`SourceEstimate`](../../SharpLN/CompactSources.lean)
   bounds the number of connected components of a product of
   independent graph blocks intersected with a compact
   semialgebraic set in their ambient domain. At cost $(F,D)$
   the bound is $(D+2)^{H(F)}$.
2. [`PrimitiveWalls`](../../SharpLN/OpenWalls.lean) covers the boundary
   of each [primitive compact set](../../SharpLN/Primitive.lean)
   inside the open cube by a compact
   set of measure zero. Outside a null exceptional set in the base,
   if a fiber of this cover meets an open interval, nearby fibers
   meet it too. Both sets have format at most $U(F)$ and degree
   at most $(D+2)^{H(F)}$.
3. [`Charges`](../Extension/Tables.lean) requires a
   [compact table](../../SharpLN/CompactTables.lean) within those same
   bounds for each positive-degree generator. After a coordinate change,
   membership in the generator is determined by membership in
   finitely many compact sets. Format must bound arity, and degree
   zero is reserved for empty and full sets.

A primitive compact set is a finite union of projections of
connected components of compact sources from step 1. The tables
in step 3 also allow limits of such sets at fixed costs.

## Consequences

The format and exponent in [`Criterion.lean`](Criterion.lean) are

$$
K(F)=\operatorname{stageFormat}(U,F),\qquad
E(F)=\operatorname{stageRate}\bigl(K(F),H(K(F))\bigr).
$$

One monotone primitive-recursive function `stageRate` works for
every $U$. The bound $K(F)\ge F$ depends only on $U$ and $F$.
If $U$ is primitive recursive, so is $K$. If $H$ is also primitive
recursive, then $E$ is primitive recursive.

| Result in `SharpLN.Uniform` | Conclusion |
| --- | --- |
| `covers_of_walls` | The first two hypotheses suffice for simultaneous compact covers. |
| `table_of_walls` | Every set of cost $(F,D)$ in the resulting filtration has a compact table of format $K(F)$ and degree at most $(D+2)^{E(F)}$. This includes quantified formulas. |
| `cells_of_walls` | For $N>0$ such sets, a compatible cylindrical decomposition has at most $(N+D+2)^{E(F)}$ cells. Each costs at most $(K(F),(D+2)^{E(F)})$, independently of $N$. |
| `sharp_of_walls` | The filtration keeps the given generator costs and defines exactly the sets expressible in the given language. It uses $E\ge K$ for the single bound in [`Extension.Sharp`](../Extension/Sharp.lean). |

## Construction

[Scale](Scale.lean) and [Covers](Covers.lean) bound successive
compact covers. [Selection](Selection.lean) recovers a continuous
wall using components of a single input. [Cells](Cells.lean)
tracks the number of cells separately from each cell’s degree.

[Format](Format.lean) and [Queries](Queries.lean) show where the
proof evaluates the bounds. If a table has format $x$, the
selection step uses a cover estimate at $2x+2$. The final $K(F)$
accounts for this even at the last step of the cell construction.
Monotonicity then lets $H(K(F))$ bound every required value of $H$.
See the [scalar extension](../Geometry/Step.lean) for an application
and the [tower bounds](../Tower/Bounds.lean) for iteration.
