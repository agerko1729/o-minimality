# O-minimality

An expansion of the real field is **o-minimal** if every definable subset
of the line is a finite union of points and intervals. These five papers
ask which functions can be added while preserving o-minimality and how
to bound the number of connected components of a definable set.

## Papers and proof status

| Paper (PDF) | Source | Lean |
| --- | --- | --- |
| [Dulac maps and first returns](papers/dulac/paper.pdf) | [LaTeX](papers/dulac/paper.tex) | [Proof guide](papers/dulac/README.md) |
| [Correspondence maps and almost regular germs](papers/speissegger/speissegger-arxiv.pdf) | [LaTeX](papers/speissegger/main.tex) | [Proof guide](papers/speissegger/README.md) |
| [Kneser’s tetration](papers/kneser/paper.pdf) | [LaTeX](papers/kneser/paper.tex) | [Proof guide](papers/kneser/README.md) |
| [Log-Noetherian and Pfaffian structures](papers/sharp-ln/paper.pdf) | [LaTeX](papers/sharp-ln/paper.tex) | [Proof guide](papers/sharp-ln/README.md) |
| [Algebraic period functions](papers/sharp-periods/paper.pdf) | [LaTeX](papers/sharp-periods/paper.tex) | [Proof guide](papers/sharp-periods/README.md) |

To check a result, [choose the claim and its verification command](docs/Claims.md).
The [point-by-point review response](docs/ReviewResponse.md) explains
the differences between the written and formal proofs. The papers make
no claim that a single o-minimal
expansion defines all five classes. These AI-assisted preprints await
independent peer review.

## Main results

### Dulac maps and first returns

A Dulac map follows a trajectory from an inlet to its first hit on
an outlet. One o-minimal expansion defines these germs for analytic
planar fields at hyperbolic saddles, isolated saddle-nodes and
topological saddles. For polynomial fields of bounded degree, first
returns to connected definable sets are jointly definable in the
coefficients and starting point. The paper gives a
[criterion for disconnected targets](papers/dulac/README.md#disconnected-return-targets).

### Correspondence maps and almost regular germs

One o-minimal expansion defines both the geometric correspondence
maps of analytic fields on the sphere and representatives of almost
regular germs. This answers two questions of Speissegger with
[a qualification for scalar coordinates](papers/speissegger/README.md#results).
If the charts extend analytically only through the near ends, the
scalar maps are defined on sufficiently short one-sided intervals.
It also defines maximal solutions of scalar differential equations
jointly in the initial data and parameters of a globally subanalytic
family with continuously differentiable right sides on open phase domains.
For a jointly analytic family on the sphere, [Corollary 1.1](papers/speissegger/speissegger-arxiv.pdf#page=2)
gives a uniform bound on the number of limit cycles over each compact
parameter set, without a genericity assumption.

### Kneser’s tetration

Kneser’s tetration satisfies $T(0)=1$ and $T(x+1)=e^{T(x)}$ for $x>-2$.
Adjoining it to the real field with restricted analytic functions and
exponentiation preserves o-minimality.
The proof adapts the shifted-exponential argument of
[Chernikov, Kaplan and Padgett](https://github.com/archernikov/abel-formalization/blob/8edcec87696bda6a7253221a3007da97d1db4b65/README.md).
Two distinct normalized solutions of the tetration equation cannot
both be definable in the same o-minimal expansion.

### Sharp o-minimality for log-Noetherian and Pfaffian structures

At fixed format, the number of connected components grows at most
polynomially in the degree. The bounds allow quantifiers, unrestricted
exponentiation and Pfaffian chains whose derivative rules and output
maps are definable over the log-Noetherian base. In the prefix
convention, the rule for state $i$ uses only the independent variables
and states through $i$. The paper gives
conditions for assigning degree one to every graph in a family.

### Sharp o-minimality for algebraic periods

The real field with single-valued scalar branches of algebraic periods
on semialgebraic domains admits effective sharp cell decomposition.
The paper derives graph bounds from descriptions of the fibers and
forms. For singular pairs these descriptions include a supplied diagram.
The [bounds calculator](papers/sharp-periods/README.md#calculate-a-bound)
gives a numerical example for an elliptic integral. Browse the
[Lean proofs by topic](papers/sharp-periods/formal/README.md#guides-by-topic)
or [look up a module](papers/sharp-periods/formal/guides/modules.md).

## Builds, sources and licenses

- [Build the root Lean project](docs/Verification.md) or [run the checks for individual papers](docs/Extensions.md). Kneser’s tetration and the correspondence theorems use separate Lean projects.
- [Read this edition’s verification record](docs/receipts/2026-12-21-r1/checks.md) and the [internal review of the five proofs](docs/AdversarialReview.md).
- [See credits and licenses](CREDITS.md) for mathematical sources, software dependencies and the role of OpenAI Codex. The software licenses do not cover the manuscripts.
- [Cite the papers or software](CITATION.bib) and [report a correction](CONTRIBUTING.md).
