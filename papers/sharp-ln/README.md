# Effective sharp o-minimality of log-Noetherian exponential and Pfaffian structures

[PDF](paper.pdf) · [LaTeX](paper.tex) · [Lean guide](#what-to-read) · [Review response](../../docs/ReviewResponse.md#log-noetherian-and-pfaffian-structures)

How many connected components can a set have if its defining formula
uses log-Noetherian (LN) functions? The paper assigns each set two
costs, **format** $F$ and **degree** $D$. In each of the structures
below, one bound $(D+2)^{E(F)}$ works in every dimension, with $E$
primitive recursive. At fixed format the bound is polynomial in degree.
Lean also proves sharp cylindrical cell decomposition in each structure.
To reproduce the pagination of the PDF, run
`xelatex -no-shell-escape -halt-on-error paper.tex` three times here.

## What to read

- **Unrestricted exponential.** [Theorem 1.2 and Corollary 1.3](../../SharpLN/MainTheorem.lean)
  cover the real field with all real LN graphs and $x\mapsto e^x$.
  The graphs have degree one. Format accounts for arity, the LN
  differential data and the margin of holomorphic extension.
  Section 1.2 gives the costs of quantified formulas. The [proof in §9.5](paper.pdf#page=47) constructs the LN filtration before adding the exponential.
- **Pfaffian chains.** [Theorem 1.1](../../SharpPfaffian/Pfaffian/Original.lean)
  addresses [Binyamini’s Conjecture 4](https://arxiv.org/pdf/2405.16963v1#page=8).
  The solutions and their outputs are analytic on open real cells with
  LN-definable analytic walls. The derivative rules for state $i$
  use states $1,\ldots,i$. The partial rules and output map must
  have LN-definable graphs covering all attained arguments.
  [Section 1.1](paper.pdf#page=2) gives the cost formulas. [Appendix A](paper.pdf#page=58) tests the domain and argument conventions.
- **Sources and scope.** [Section 1.5](paper.pdf#page=7) explains which
  versions of Binyamini and Novikov’s conjectures about exponential,
  restricted Noetherian functions and Q-functions follow.
  [Appendix A.1](paper.pdf#page=58) derives sharpness with exponential
  from results of Carmon and of Binyamini, Carmon and Novikov once
  the LN base has sharp cell decomposition. Bounding the costs of
  the specified graphs requires a separate argument. Section 11
  compares the written and formal proofs. An independent
  [Lean proof and instructions](../../docs/SharpLN.md#adjoining-exponential-to-a-sharp-base)
  cover the generated exponential filtration of Conjecture 25 for
  a base with sharp cell estimates and only trivial degree-zero sets.

**When does a Pfaffian graph have degree one?** For any chosen family
of supported chains on open LN-definable domains, the expansion by
their outputs is effectively sharp. To guarantee degree one at the
proposed formats, bound the stage, format and degree of each graph
in one tower of scalar extensions by a common primitive-recursive
function of the proposed format. Counting the chain length and
[base descriptions of the domain, rules and output](../../SharpPfaffian/Pfaffian/Counted.lean)
suffices. For a base other than LN, the
[relative Lean theorem](../../SharpPfaffian/Pfaffian/Main.lean)
assumes an effective cell bound and reserves degree zero for empty
and full sets.

[Section 11](paper.pdf#page=57) identifies results with written proofs
only. These include Proposition 9.1 on the optimal unary exponent
$2^{F-1}$ for expressions built from polynomial zero sets.

## Individual Rolle leaves

[Corollary 10.3](paper.pdf#page=54) bounds the cost of each Rolle
leaf in the Pfaffian closure. Suppose the open domain and the
relation “$v$ belongs to the hyperplane at $x$” both cost $(F,D)$,
with $D>0$. Then each leaf costs $(F+1,D)$ **in the same filtration**.
An arbitrary family of choices need not be jointly definable.

The [Lean statement](leaves/LeafStatement.lean) starts from an
effective sharp cell estimate on the base. The
[proof](leaves/LeafCosts.lean) constructs a sharp filtration of the
least expansion closed under the specified leaves. It retains every
positive base cost even if degree zero was nontrivial. Two steps are
on paper. Section 9 gives cell estimates starting from unary bounds,
and Section 10 identifies the least expansion with the full Pfaffian
closure using results of Lion and Speissegger and of Jones and
Speissegger. See the [proof guide](../../docs/SharpPfaffian.md#individual-rolle-leaves)
for the geometric hypotheses, proof modules and replay command.

## Scalar equations in Lean

Let $f$ solve $f'=q(x,f)$ analytically on an open interval. Suppose
$q$ is $C^1$ near every $(x,f(x))$. Its graph restricted to a set
containing all these points has cost $(F,D)$ in the LN-exponential
filtration. For a polynomial $p$ of degree at most $d$,
either $f=p$ throughout or there are at most
[$9(D+2d+6)^{E(F+1)}$ intersections](formal/ChargedCrossings.lean).
The [proof](formal/ScalarCrossings.lean) tests the
[sign of $q(x,p(x))-p'(x)$](formal/ResidualTests.lean)
where the rule is defined. It requires no base-definability of $f$.

**Why charge the whole rule used by the solution?** In
[§A.6](formal/PfaffianCharge.lean) each solution maps $(-1,1)$
onto itself. The [rule restricted to $(-1/16,1/16)$](formal/DiscBudget.lean)
always costs at most $(50,1)$. Yet the solution meets the diagonal
at [exactly $2n-1$ points](formal/ScalarDiagonal.lean).
Both full graphs escape any proposed common cost bound.

## Rebuild and run the examples

From this directory, use Tectonic and Python 3.8 or later.

~~~sh
tectonic paper.tex
python -B checks/run_checks.py
~~~

The [eight Python checks](checks/run_checks.py) test examples and
inequalities with the standard library. Keep assertions enabled.

From the repository root, use the [pinned Lean toolchain](../../lean-toolchain)
and [dependencies](../../lake-manifest.json). The
[standalone proof of Proposition A.1](checks/MixedRows.lean)
permits a choice **for each row** between a partial prefix rule and
a locally triangular analytic rule.

~~~sh
lake exe cache get
lake build SharpPfaffian
lake env lean -DwarningAsError=true papers/sharp-ln/checks/MixedRows.lean
~~~

For kernel replay, see the [verification guide](../../docs/Extensions.md).
The groups `pfaffian`, `sharp-ln` and `review-sharp-ln` cover the Pfaffian
library, the scalar examples and the row-by-row result, respectively.
The [LN](../../docs/SharpLN.md) and [Pfaffian](../../docs/SharpPfaffian.md)
library guides give the targets and audit instructions.

This research draft has no human byline and awaits independent peer
review. [OpenAI Codex assisted with the work](../../CREDITS.md).
The software licenses do not license the manuscript.
