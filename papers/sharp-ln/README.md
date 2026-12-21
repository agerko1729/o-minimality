# Effective sharp o-minimality of log-Noetherian exponential and Pfaffian structures

[Read the manuscript (PDF)](paper.pdf) · [Standalone LaTeX](paper.tex) · [Adversarial review](REVIEW.md) · [Example checks](checks/)

This AI-assisted research draft was revised on 21 December 2026. It has received no independent peer review. No human byline has been assigned.

**Lean proves both main conclusions on the readings specified in §12.** Start with the
[Theorem 1.1 statement](../../SharpPfaffian/Pfaffian/Original.lean)
and [proof guide](../../docs/SharpPfaffian.md) for analytic Pfaffian
chains on open real cells with LN-definable analytic walls. The same result holds for any choice of
supported graphs on open definable domains. The proof separates
sharpness of the structure from the common comparison needed to charge
a chosen family by its original formats. The [SharpLN library](../../docs/SharpLN.md)
proves Theorem 1.2 and Corollary 1.3. Several proofs use different
methods from the text. For other bases, the formal relative theorem
requires an effective cell bound and trivial degree zero. The LN
base meets these requirements.

Two new results are written proofs outside Lean. Proposition 9.1 gives
the optimal exponent $2^{F-1}$ in the unary component bound for the
polynomial expression filtration. Corollary 10.3 gives effective
sharpness of the full Pfaffian closure and bounds each Rolle leaf
from its domain and hyperplane distribution. The [review](REVIEW.md#does-the-full-pfaffian-closure-have-sharp-costs)
distinguishes the two arguments for the closure from the proof of
the cost of a leaf.

The [standalone proof for Proposition 11.1](checks/MixedRows.lean)
allows arbitrary partial prefix rules and locally triangular analytic
rules **in different rows of the same chain**. The earlier family
result made this choice for each whole chain. After building
`SharpPfaffian`, run the following command from the repository root.

```sh
lake env lean -DwarningAsError=true papers/sharp-ln/checks/MixedRows.lean
```

This check is separate from the archived kernel exports.

## Scalar equations in Lean

Suppose the graph of a partial rule $q(x,y)$ has format $F$ and degree
$D$ in a sharp LN-exponential filtration with exponent $E$. Let $f$
solve $f'(x)=q(x,f(x))$ analytically on an open interval contained in
the independent-variable domain. The charged graph must cover the
solution, and the rule must be $C^1$ near each solution point.
For a real polynomial $p$ of degree at most $d$, either $f=p$
throughout or the [number of intersections](formal/ChargedCrossings.lean)
is at most $9(D+2d+6)^{E(F+1)}$. There is no base-definability
hypothesis on $f$.

The [crossing argument](formal/ScalarCrossings.lean) partitions by
the sign of $q(x,p(x))-p'(x)$ on the rule domain. On intervals of
strict sign two crossings are impossible. On intervals of equality
local ODE uniqueness and analytic continuation apply. The
[sign tests](formal/ResidualTests.lean) need two polynomial equations
and one auxiliary coordinate.

The [counterexample in §11.6](formal/PfaffianCharge.lean) has the same
domain and image $G=(-1,1)$ for every solution. Each rule and solution
is individually LN-definable on $G$. The [local rules](formal/DiscBudget.lean)
on $(-1/16,1/16)$ have cost at most $(50,1)$. The
[exact count](formal/ScalarDiagonal.lean) of $2n-1$ diagonal
intersections forces **both** full graphs beyond any given pair of
bounds in the same example. Analytic continuation from the small
interval is unique. The obstruction concerns the cost of that
continuation. See the [build and replay guide](../../docs/Extensions.md).

## What to read

- **Unrestricted exponentiation.** Theorem 1.2 gives an effective sharp filtration of $\mathbb R_{\mathrm{LN},\exp}$ and sharp cell decomposition. Corollary 1.3 spells out the costs of quantified formulas. The component bound is $(D+2)^{E(F)}$, with $E$ primitive recursive. LN graphs enter at degree one with format controlled by Binyamini’s original LN data and arity. There is no dependence on annular modulus or on the Pfaffian conventions in (147)–(148).
- **Pfaffian extension.** Theorem 1.1 addresses [Binyamini’s Conjecture 4](https://arxiv.org/pdf/2405.16963v1#page=8) for analytic chains with base-definable rules on the indicated prefixes and a base-definable output. The theorem distinguishes existence of a sharp filtration from assigning original presentation costs. Sections 11.1–11.3 explain the missing permutations in (7), the unspecified domain in (147), and a second route using analytic continuation. Sections 11.5–11.6 show why some weaker readings fail.
- **Prior work.** Section 1.4 identifies earlier effective zero and component bounds, the proposed reduction to the LN base, and known sharp results for unrestricted exponentiation. Page 2 links to the main steps of the argument.

## Rebuild and run the examples

From this directory, run the following commands with Tectonic and Python 3.8 or later.

```sh
tectonic paper.tex
python -B checks/run_checks.py
```

The source contains its own bibliography and needs no external figures. The eight checks use only the Python standard library and require assertions to be enabled. They cover selected identities, examples and inequalities. They cannot establish the general theorems.

OpenAI’s Codex was used in the mathematical development, review and preparation of the manuscript. The repository’s software licenses do not confer a license on the manuscript.
