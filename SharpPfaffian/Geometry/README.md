# Triangular graph geometry

[Main Lean theorem](../Geometry.lean) · [Pfaffian proof guide](../../docs/SharpPfaffian.md) · [Paper, §§6, 10 and Appendix A](../../papers/sharp-ln/paper.pdf) · [Review response](../../docs/ReviewResponse.md#log-noetherian-and-pfaffian-structures)

How can one adjoin all solutions of a triangular differential system
and still count connected components polynomially in degree?
`SharpLN.Triangular.geometry_verified` proves `Claims`, which
collects the polynomial case, the scalar extension step and the
results for analytic branches and families.

## Two ways to give a derivative rule

Let $g$ be a $C^1$ solution with $n$ states on an open base-definable
domain $G$. A row specifies the partial derivatives of state $i$.

- A [partial prefix rule](../Chain/Data.lean) reads input coordinates
  and states up to $i$. Its arguments can be omitted or repeated.
  Charge the partial graph on a domain covering all attained arguments.
  No smooth extension of the rule is needed.
- An [analytic row](LocalRule.lean) uses coefficients analytic on an
  open set of input and state variables containing the solution graph.
  Charge that set and the coefficient graphs there. The coefficients
  must be locally independent of later states near the solution.
  [Supplied](Omitted.lean) permits omitted or repeated arguments here too.

[FamilyClaims](Families.lean) treats both kinds of systems in one
family. [Proposition A.1](../../papers/sharp-ln/checks/MixedRows.lean)
allows the choice **inside a single system, separately for each row**.
To verify the standalone supplement, follow the
[check instructions](../../papers/sharp-ln/README.md#rebuild-and-run-the-examples).

## Results and proof steps

The relative results start from [`Extension.Sharp`](../Extension/Sharp.lean).
The base must supply sharp cell bounds and have only empty and full
sets at degree zero. For effectiveness the base rate must be
primitive recursive.

| Result in `SharpLN.Triangular` | Role |
| --- | --- |
| [`Descent.bound`](Estimate.lean) | Bounds components of intersections of a prefix graph with compact tests, using extrema and crossings on curves. |
| [`polynomial_extension`](SignExtension.lean) | Proves effective sharpness for polynomial derivative rules on open semialgebraic restrictions. |
| [`scalar_step_family` and `scalar_step`](Step.lean) | Give uniform bounds for adjoining a chosen family of scalar graphs or all such graphs. [Reconstruction](RecoveryCost.lean) recovers the graph over open cells and takes relative closure. |
| [`selected_cost`](BranchCost.lean) | Bounds the union of the fiber components picked by a continuous section of an open set. The section itself need not be definable. |
| [`AnalyticSystem.output_cost`](AnalyticGraphs.lean) | Bounds tests of the states, input and free coordinates at stage $n$, after $n$ scalar extensions. |

For an analytic row, [branch selection](Prepare.lean) fixes the earlier
coordinates. The identity theorem then extends local independence
along the selected component. This produces a partial prefix rule
without adding the section as a predicate.

[`branches_verified`](../Geometry.lean) gives one monotone
primitive-recursive function $u$ for the base. For an
[`AnalyticSystem`](AnalyticSystem.lean) of cost $(F,D)$, its joint graph
and base tests of cost $(F,D)$ obey the bound
$(u(F),(D+2)^{u(F)})$ at stage $n$. The input and free coordinates
of a test together must number at most $F$.
