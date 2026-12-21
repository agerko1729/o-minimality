# O-minimality of correspondence maps and almost regular germs

[PDF](speissegger-arxiv.pdf) · [LaTeX](main.tex) · [Lean guide](#lean-entry-points) · [Review](ADVERSARIAL.md)

**One o-minimal expansion works throughout.** It contains the real field with restricted analytic functions and unrestricted exponentiation. A formula may use trajectory maps and almost regular germs together, with quantifiers and real parameters. Every set it defines on the line is a finite union of intervals and points.

## Results

* **Theorem A.** For analytic tangent fields on the sphere, the expansion defines the full geometric correspondences between the ends of trajectories in a cell. In analytic coordinates extending through the ends, it defines the scalar maps on sufficiently short one-sided intervals. It also defines a short representative of every almost regular germ. This addresses Speissegger's questions on [correspondences](https://math.mcmaster.ca/~speisseg/blog/?p=14380) and [germs](https://math.mcmaster.ca/~speisseg/blog/?p=14452). Oscillation at the far end of a scalar interval can prevent definability on the whole interval.
* **Theorem B.** For a globally subanalytic family $Y'=f(a,x,Y)$, the maximal solution graphs are jointly definable in the parameter $a$ and the initial point. Each phase domain must be open and the slope continuously differentiable in $(x,Y)$. No continuity in $a$ is required.
* **Theorem C.** At fixed polynomial degree, first returns to connected definable sections with any fixed number of ordered marks are jointly definable. First hits of another target are local to a prescribed oriented passage. Semialgebraic families of sections detect limit cycles by isolated fixed points of partial return maps in the common expansion. Arbitrarily many extra circuits can destroy joint definability. This is a local interpretation of [Speissegger's proposal](https://arxiv.org/abs/1804.03585).

[Kaiser, Rolin and Speissegger](https://doi.org/10.1515/crelle.2009.081) proposed a common expansion for transition maps. The [Dulac paper](../dulac/README.md) treats joint polynomial returns to connected targets. Section 1.1 identifies the inputs from that work and the [Hilbert16 exposition](https://hexagonmath.org/2612.02523v1). The paper gives no numerical limit-cycle bound as a function of degree.

[Proposition 10.2](speissegger-arxiv.pdf#page=36) gives a common Lipschitz bound for oriented parametrizations of cycles in one globally subanalytic family. If the cycles converge as sets, a subsequence of the parametrizations converges to a definable loop. The loop may retrace its path. The [counterexample](ADVERSARIAL.md#would-one-jointly-smooth-family-suffice-in-proposition-102) shows that smooth dependence alone cannot guarantee the bound. This proposition and the counterexample are outside Lean.

## Lean entry points

Start with [the short statement of the two conjectures](anc/TwoConjectures.lean). Appendix B explains what Lean checks. Section B.6 identifies endpoints and functions on rays that both the written and formal expansions define. It does not establish equality of the two expansions.

| Topic | Statement | Proof |
| --- | --- | --- |
| Simultaneous theorem | [Statement](anc/MethodsClaims.lean) | [Proof](anc/MethodsProof.lean) |
| Puiseux reduction | [Cases](anc/PuiseuxQuestion.lean) · [Descent](anc/PuiseuxDescentQuestion.lean) | [Reduction](anc/PuiseuxReduction.lean) · [Fixed rectangle](anc/PuiseuxFixed.lean) |
| Separate rectangle theorem | [Statement](anc/PuiseuxStandaloneQuestion.lean) | [Proof](anc/PuiseuxStandalone.lean) |
| Polynomial sections | [Statement](anc/AlgebraicQuestion.lean) | [Proof](anc/AlgebraicProof.lean) |
| Stratification of one analytic field | [Statement](anc/StrataQuestion.lean) | [Proof](anc/StrataProof.lean) |
| Joint choice and progression | [Choice](formal/UniformQuestion.lean) · [Progression](formal/JointQuestion.lean) | [Choice](formal/UniformProof.lean) · [Progression](formal/JointProgression.lean) |
| Unique outgoing cell | [Statement](formal/OutgoingQuestion.lean) | [Analytic field](formal/Outgoing.lean) · [Smooth family](formal/OutgoingSmooth.lean) |
| Local equations for scalar endpoints | [Statement](formal/WindowsQuestion.lean) | [Proof](formal/WindowsProof.lean) · [Counterexample](checks/AnalyticWindow.lean) |
| Semialgebraic sections | [Statement](formal/ExtensionsQuestion.lean) | [Proof](formal/Extensions.lean) |

[AppendixClaims](anc/AppendixClaims.lean) includes the polycycle counterexamples. The turning argument for supplied stratifications (§6.3) is on paper.

## Rebuild and verify

### Paper

Run `pdflatex -no-shell-escape -halt-on-error main.tex` three times in `papers/speissegger`. The [arXiv ZIP](speissegger-arxiv.zip) contains the TeX and the standalone sources in `anc/`. See also the [submission metadata](metadata.txt).

### Standalone Lean project

Use Git, Python 3.11+, Lean 4.35.0 with Lake, and the [export and replay tools](anc/README.txt). Start at the repository root. Extraction verifies the [source archive](anc/lean-sources.json) and requires a fresh destination. Keep the extracted dependency pins and the adjacent files in `anc/`.

~~~sh
cd papers/speissegger/anc
python extract.py speissegger
cd speissegger/lean
lake build
python ../../check_methods.py --all-checkers
python ../../check_method_controls.py
~~~

The [replay script](anc/check_methods.py) compares 39 closed theorem types and audits 105 targets. The six checker modes share some code. All [six deliberately altered definitions](anc/check_method_controls.py) must fail comparison. The [ancillary guide](anc/README.txt) lists the permitted axioms, exclusions, tool versions and offline build steps.

### Repository checks

The modules in `formal/` and `checks/` are outside the ZIP. Return to the repository root with the [root dependencies](../../lake-manifest.json), `leanexport` and `leanchecker`.

~~~sh
python scripts/check_extensions.py speissegger --replay
python scripts/check_extensions.py review-speissegger --replay
~~~

The first command checks [joint stratification, progression, Tarski–Seidenberg and the other formal targets](formal/targets.txt). The second checks the [scalar endpoint counterexample](checks/targets.txt). Both replay the exports with Lean's kernel. See the [verification record](../../docs/AdversarialReview.md).

This unsigned preprint used OpenAI Codex for mathematics, formalization, writing and review. It awaits independent human refereeing.
