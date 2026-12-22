# O-minimality

An expansion of the real field is **o-minimal** if every definable subset
of the line is a finite union of points and intervals. These five papers
ask which functions can be added while preserving o-minimality and how
to bound the number of connected components of a definable set.

## Papers and proof status

| Paper (PDF) | Source | Lean |
| --- | --- | --- |
| [Dulac maps and first returns](papers/dulac/paper.pdf) | [LaTeX](papers/dulac/paper.tex) | [Proof guide](papers/dulac/README.md) |
| [Global finiteness on the sphere](papers/speissegger/speissegger-arxiv.pdf) | [LaTeX](papers/speissegger/main.tex) | [Proof guide](papers/speissegger/README.md) |
| [Kneser’s tetration](papers/kneser/paper.pdf) | [LaTeX](papers/kneser/paper.tex) | [Proof guide](papers/kneser/README.md) |
| [Log-Noetherian and Pfaffian structures](papers/sharp-ln/paper.pdf) | [LaTeX](papers/sharp-ln/paper.tex) | [Proof guide](papers/sharp-ln/README.md) |
| [Algebraic period functions](papers/sharp-periods/paper.pdf) | [LaTeX](papers/sharp-periods/paper.tex) | [Proof guide](papers/sharp-periods/README.md) |

[Start with the statement and proof guide](docs/Claims.md). It lists what each
proof checks and which arguments remain on paper. To build and replay the
five main proofs, run

~~~sh
python scripts/check_headlines.py
~~~

See [requirements and individual commands](docs/HeadlineBuild.md).
The papers are unsigned, AI-assisted and awaiting independent peer
review. [Contact the project](https://github.com/agerko1729/o-minimality/issues)
to report an error. The five expansions need not coincide.

**Source of the two dynamics papers.** The Dulac and sphere arguments
use intermediate theorems of the [376-page Hilbert16 exposition and
Lean library](https://github.com/agerko1729/hilbert-16-uniform/tree/b415e7ba0ec3fc30b65fb2a4bc1564c7a0f9f2b2).
Its [source record](https://github.com/agerko1729/hilbert-16-uniform/blob/b415e7ba0ec3fc30b65fb2a4bc1564c7a0f9f2b2/formalization.yaml)
identifies a private anonymous manuscript of 944 pages and reports only
AI review. The public proofs can be checked without that manuscript.
They exclude the library’s final limit-cycle bound.

## Main results

### Dulac maps and first returns

A Dulac map follows a trajectory from an inlet to its first hit on
an outlet. One o-minimal expansion defines these germs for analytic
planar fields at hyperbolic saddles, isolated saddle-nodes and
topological saddles. For polynomial fields of bounded degree, first
returns to connected definable sets are jointly definable in the
coefficients and starting point. The paper gives a
[criterion for disconnected targets](papers/dulac/README.md#disconnected-return-targets).

### Global finiteness on the sphere

[Theorem D](papers/speissegger/speissegger-arxiv.pdf#page=1) proves the
Global Finiteness Conjecture for [singular line fields](papers/speissegger/analytic-lines/LineQuestion.lean).
One bound on the number of limit cycles works over any compact
parameter set. The local generators must be jointly analytic with
continuous, nowhere-zero multipliers on entire overlaps in each sphere,
including singularities. [Corollary 1.1](papers/speissegger/compact/CompactQuestion.lean)
treats global tangent vector fields. [Theorem E](papers/speissegger/cyclicity/CyclicityQuestion.lean)
gives local finite cyclicity for vector fields on the sphere and in
the plane. See the [proofs in §10.1](papers/speissegger/speissegger-arxiv.pdf#page=38).
The paper also gives a common o-minimal
expansion for maximal scalar solutions, geometric correspondence maps
and almost regular germs. For the two questions of Speissegger, see
[the condition on the scalar coordinates](papers/speissegger/README.md#results).

### Kneser’s tetration

Kneser’s tetration satisfies $T(0)=1$ and $T(x+1)=e^{T(x)}$ for $x>-2$.
Adjoining it to the real field with restricted analytic functions and
exponentiation preserves o-minimality.
The proof adapts the shifted-exponential argument of
[Chernikov, Kaplan and Padgett](https://github.com/archernikov/abel-formalization/blob/8edcec87696bda6a7253221a3007da97d1db4b65/README.md).
Two distinct normalized solutions of the tetration equation cannot
both be definable in the same o-minimal expansion.

### Sharp o-minimality for log-Noetherian and Pfaffian structures

The paper treats Binyamini’s Conjecture 4 for the chain convention below.
At fixed format, the number of connected components grows at most
polynomially in the degree. The bounds allow quantifiers, unrestricted
exponentiation and Pfaffian chains whose derivative rules and output
maps are definable over the log-Noetherian base. In the prefix
convention, the rule for state $i$ uses only the independent variables
and states through $i$. The paper gives
conditions for assigning degree one to every graph in a family.
For [individual Rolle leaves](docs/SharpPfaffian.md#individual-rolle-leaves),
one filtration charges one extra unit of format and keeps the same
positive degree at every stage.

### Sharp o-minimality for algebraic periods

The real field with single-valued scalar branches of algebraic periods
on semialgebraic domains admits effective sharp cell decomposition.
The paper derives graph bounds from descriptions of the fibers and
forms. For singular pairs these descriptions include a supplied diagram.
For the [Legendre oval](papers/sharp-periods/paper.pdf#page=9),
[Lean proves](papers/sharp-periods/oval-rolle/OvalStatement.lean) that a
conic test has at most **107 connected components** on the full parameter
domain when the substitution and weight have degree at most five.
The [calculator](papers/sharp-periods/README.md#calculate-a-bound)
evaluates the bound for other degrees. The general period theorem uses the
log-Noetherian theorem and equations for weighted volumes. Browse the
[Lean proofs by topic](papers/sharp-periods/formal/README.md#guides-by-topic)
or [look up a module](papers/sharp-periods/formal/guides/modules.md).

## Builds, sources and licenses

- [Build the root Lean project](docs/Verification.md) or [run the checks for individual papers](docs/Extensions.md). Kneser’s tetration and the correspondence theorems use separate Lean projects.
- [Review response and verification](docs/ReviewResponse.md) · [Individual replay commands](docs/Claims.md#individual-replay-commands) · [Tagged edition checks](docs/receipts/2026-12-22-r3/checks.md).
- [See credits and licenses](CREDITS.md) for mathematical sources, software dependencies and the role of OpenAI Codex. The software licenses do not cover the manuscripts.
- [Cite the papers or software](CITATION.bib) and [report a correction](CONTRIBUTING.md).
