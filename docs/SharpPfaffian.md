# Analytic Pfaffian extension of the log-Noetherian structure

**Start with [`sharp_ln_pfaffian_original`](../SharpPfaffian/Pfaffian/Original.lean).**
It proves the closed proposition `OriginalClaims` in the namespace
`SharpLN.Pfaffian`. This is [Theorem 1.1](../papers/sharp-ln/paper.pdf)
on the paper's reading of (146)–(148). See [§1.1](../papers/sharp-ln/paper.pdf#page=2) for the general stage bound and [§10.2](../papers/sharp-ln/paper.pdf#page=53) for the proof. The concrete input bound on page 1 is checked by [input_comparison](../SharpPfaffian/Pfaffian/Original.lean) for every selection of outputs.
[Theorem 1.2](SharpLN.md) supplies the LN base. It has a separate
proof and verification record.

For [Corollary 10.3](../papers/sharp-ln/paper.pdf#page=54), see
[Individual Rolle leaves](#individual-rolle-leaves). Its Lean proofs
use a separate sequence of extensions.

## What the theorem says

The language expands the ordered real field with real parameters,
real LN graphs and the output graphs of analytic chains on
[open cylindrical cells](../SharpPfaffian/Pfaffian/Selection.lean)
with LN-definable analytic walls. These real cells can be unbounded.
Each partial derivative of state $i$
is a base-definable function of states $1,\ldots,i$. The output
is an analytic function given by a base-definable map of the states.
The maps can be partial. Their domains must contain every attained
argument, and their full partial graphs must be LN-definable.
Analyticity is required of the solution and the composite output.
The [witness](../SharpPfaffian/Pfaffian/Witness.lean) uses actual
Fréchet derivatives on coordinate vectors. The initial state
images need no definability or cost assumption.

One filtration with monotone primitive-recursive exponents $e,u$
has the following properties.

- It exhausts exactly the first-order definable sets in the chosen
  language. The sharp polynomial, Boolean, cylinder and projection
  rules hold at their stated pairs.
- A set of format $F$ and degree $D$ has at most $(D+2)^{e(F)}$
  connected components, in every arity.
- Any $N\ge1$ sets at that pair admit a compatible cylindrical
  partition with at most $(N+D+2)^{e(F)}$ cells. Each cell costs
  at most $(u(F),(D+2)^{e(F)})$. Every finite wall at every level
  is first-order definable in the same language.
- Original LN graphs of arity $a$ and integer format $k$ cost
  $(\max(2,k,a),1)$. This includes bounds on an unattained infimum
  and all the recursive rounding conventions in `SharpLN`.

Fix a family of Pfaffian graphs and a common primitive-recursive
bound in $k$ on their stage, format and degree in one tower.
Then the same filtration can give the family the original
degree-one charges as well. The [finite-data comparison](../SharpPfaffian/Pfaffian/Counted.lean)
shows how to meet this condition by counting the chain length,
domain, literal prefix rules and output map. The
[scalar counterexample](../papers/sharp-ln/formal/PfaffianCharge.lean)
shows why counting just a small restriction of each rule is insufficient.

## Other closed results

| Name in `SharpLN.Pfaffian` | Range |
| --- | --- |
| [`all_choices`](../SharpPfaffian/Pfaffian/Original.lean) | All LN graphs with any choice of Pfaffian witnesses, including all supported outputs on arbitrary open definable domains |
| [`input_comparison`](../SharpPfaffian/Pfaffian/Original.lean) | Simultaneous charges from bounds on the actual base data |
| [`o_minimal`](../SharpPfaffian/Pfaffian/Line.lean) | Decomposition into intervals and points over any set of real parameters |
| [`relative_extension`](../SharpPfaffian/Pfaffian/Main.lean) | Bases satisfying `Extension.Sharp` with a primitive-recursive rate, triangular $C^1$ systems, full joint graphs and tests of the states, input and extra free coordinates |

[What the relative theorem assumes](../SharpPfaffian/Extension/Sharp.lean)
matters for other bases. Its `cells` field supplies sharp cylindrical
decomposition, and `zero` reserves degree zero for the empty and full
sets. The latter convention preserves every positive charge. Degree-zero
constant polynomial equations suffice for the two sets (§10.2).
The formal conclusion names all the predicates in `Chain.Graphs A`
over the base. A [reduct](../SharpPfaffian/Extension/Reduct.lean)
gives any subfamily. In §10.1–10.2 the written proof starts from the effective unary
component axiom and retains positive base charges. The formal theorem
does not take this weaker axiom alone as its input. For the two main
theorems the [LN base](../SharpPfaffian/Extension/LNBase.lean) discharges
the stronger hypotheses.

The [analytic branch theorem](../SharpPfaffian/Geometry/README.md)
handles counted analytic extensions locally independent of later states.
Its family theorem allows both ordinary and analytic systems in one
family. In [the standalone proof of Proposition A.1](../papers/sharp-ln/checks/MixedRows.lean)
the disjunction is **inside** the quantifier over states. One system
can have both kinds of rows. See `SharpLN.Triangular.Mixed.Rows`,
`estimates` and `ln_mixed_extension`. The auxiliary coefficients
in `historyData` carry no cost. Every scalar step must instead use a
charged rule in `Rows.row`. No cost or definability of the later states
is an input to an analytic step.

An [application to algebraic periods](SharpPeriods.md#triangular-systems-over-periods)
uses the relative theorem on a different base. It preserves the
sharp graph bounds for intrinsic periods while adjoining finite
triangular $C^1$ systems. The [period audit](SharpPeriods.md#verification)
covers this application.

Source comments label the [branch theorem](../papers/sharp-ln/paper.pdf#page=62) as Proposition 11.1 and the [fixed-domain example](../papers/sharp-ln/paper.pdf#page=70) as §11.6. The corresponding locations are Proposition A.1 and §A.6.

## Proof guide

1. [Restrict the LN-exponential theorem](../SharpPfaffian/Extension/LNBase.lean)
   to the LN language. The [reduct proof](../SharpPfaffian/Extension/Reduct.lean)
   keeps the costs and constructs partitions within the reduct.
2. Obtain [differentiable pieces](../SharpPfaffian/Smooth/Geometry.lean)
   with controlled tangent spaces by dimension descent. Use
   [transverse crossings](../SharpPfaffian/Geometry/Estimate.lean)
   to bound components over compact tests. The [uniform partition criterion](../SharpPfaffian/Uniform.lean)
   turns the bounds into effective cells.
3. [Recover a partial scalar graph](../SharpPfaffian/Geometry/RecoveryCost.lean)
   from the regular part and the thin remainder. The [scalar step](../SharpPfaffian/Geometry/Step.lean)
   consults the preceding exponent at a format independent of that exponent.
4. [Iterate the bounds](../SharpPfaffian/Tower/Bounds.lean) by primitive
   recursion jointly in stage and format. [Substitute earlier states](../SharpPfaffian/Chain/Budgets.lean)
   to charge the full graph and its tests. The [union](../SharpPfaffian/Tower/Union.lean)
   bounds all expressions at a given pair in one common stage.
5. [Select the analytic generators](../SharpPfaffian/Pfaffian/Selection.lean),
   [retain all original LN minima](../SharpPfaffian/Pfaffian/OriginalCharges.lean)
   and [identify definability of the cells and walls](../SharpPfaffian/Extension/Language.lean).
   The [filtration fields](../SharpPfaffian/Pfaffian/Claims.lean)
   specify both polynomial bounds and their coefficient lists.

## Individual Rolle leaves

The [statements](../papers/sharp-ln/leaves/LeafStatement.lean)
use an open $U\subseteq\mathbb R^n$ and a field of hyperplanes $d$.
The two predicates charged are $U$ and $I_d=\{(x,v):x\in U,\ v\in d(x)\}$.
The field has local $C^1$ nonzero normal covectors and need not be
globally oriented. A leaf is connected, relatively closed in $U$ and
locally a $C^1$ coordinate graph tangent to $d$. These conditions
imply maximality by local uniqueness, as explained in the paper.
Every $C^1$ path in $U$ with both ends in the leaf must be tangent
to $d$ somewhere, even if the endpoints coincide. The tangency
may occur at an endpoint, as in [Speissegger, Definition 1.1](https://arxiv.org/pdf/math/9710220#page=3).

Both [proofs](../papers/sharp-ln/leaves/LeafCosts.lean) start with
primitive-recursive bounds for compatible cylindrical decomposition.
They give a sharp filtration of the **least expansion closed under
these leaves**, with primitive-recursive cell bounds. In this same
filtration, if the two predicates cost $(F,D)$ with $D>0$, each
individual leaf costs $(F+1,D)$. There is no joint definability
assertion for a family of choices.

- `SharpLN.Rolle.positive` retains every positive base cost and all
  base sets. It allows nontrivial degree-zero sets in the input.
- `SharpLN.Rolle.verified` retains every cost when degree zero in the
  input is reserved for empty and full sets.

Two steps of Corollary 10.3 are on paper. Section 9 constructs a base
with cell estimates from sharp unary bounds. Section 10 identifies
the expansion by these leaves with the full Pfaffian closure using
[Lion and Speissegger, Proposition 3.6](https://arxiv.org/pdf/math/0602196#page=18)
and [Jones and Speissegger, Theorem 1](https://math.hawaii.edu/home/jla/140-431-1-PB.pdf#page=2).

The Lean proof can be read in four steps.

1. [Local equations](../papers/sharp-ln/leaves/LeafCharts.lean) give
   the error estimate for [clean intersections](../papers/sharp-ln/leaves/LeafProduct.lean).
   The [rank tests](../papers/sharp-ln/leaves/LeafGeometry.lean)
   use only $I_d$, so there is no charge for choosing charts.
2. [Remove one leaf](../papers/sharp-ln/leaves/LeafDescent.lean)
   at a transverse extremum. Two hits in the same one-dimensional
   component would violate Rolle along a regular arc. This quantifies
   [Speissegger’s induction, Theorem 2.6](https://arxiv.org/pdf/math/9710220#page=8)
   and bounds [compact component counts](../papers/sharp-ln/leaves/LeafSources.lean).
3. [Projection walls](../papers/sharp-ln/leaves/LeafWalls.lean)
   and [compact exhaustions](../papers/sharp-ln/leaves/LeafTables.lean)
   give the inputs to the [cell theorem](../SharpPfaffian/Geometry/CompactTransfer.lean).
4. At format $F$ use stage $F$ of the sequence. The leaf is admitted
   at stage $F+1$. Earlier costs persist, so all sharp operations
   can be performed at the output stage.

From the repository root, compile this supplement and replay the
[two targets](../papers/sharp-ln/leaves/targets.txt) with their dependencies.

~~~sh
python -B scripts/check_modules.py LeafCosts --replay
~~~

## Verification

From the repository root run

```sh
lake exe cache get
python scripts/check_extensions.py pfaffian --replay
lake env lean -DwarningAsError=true papers/sharp-ln/checks/MixedRows.lean
```

The root Lake project builds `SharpPfaffian` and the shared
first-order comparison in `PeriodLanguage`. See the
[replay guide](Extensions.md#rebuild-and-replay) for the checks
on exported bodies, private declarations and forbidden dependencies.
[Target list](pfaffian-targets.txt) · [Export checksum](pfaffian-export.sha256)

The last command checks the supplement separately and prints its
axiom dependencies. The 19 December export and counts below predate it.

On 19 December 2026 all 135 new modules compiled on Windows with
Lean 4.35.0, `autoImplicit=false` and `warningAsError=true`, using
direct Lean builds in import order. The audit checked 95 targets,
2,577 project declarations and 69,842 declarations including
dependencies. Only `propext`, `Classical.choice` and `Quot.sound`
were permitted. Six negative controls passed, including rejection
of an unused private axiom and of the wrong closed theorem type.

Lean's default kernel, `lean4lean` and Nanoda all accepted the
same 567,520,935-byte export. A second export reproduced the
recorded checksum. `leanchecker --fresh SharpPfaffian` also
accepted the module and its imports starting from an empty kernel
environment. These checks establish the formal
statements. Identifying them with the intended reading of the
manuscript is a separate mathematical review.
