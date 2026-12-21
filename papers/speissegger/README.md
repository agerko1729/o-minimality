# O-minimality of correspondence maps and almost regular germs

[Paper](speissegger-arxiv.pdf) · [LaTeX](main.tex) · [arXiv source ZIP](speissegger-arxiv.zip) · [Submission metadata](metadata.txt)

[December 21 review](ADVERSARIAL.md) · [Updated checks](../../docs/AdversarialReview.md) · [Lean build instructions](anc/README.txt)

The [December 18 review](REVIEW.md), [its PDF](speissegger-referee-review.pdf)
and [verification record](verification.txt) describe the
[earlier manuscript](https://github.com/agerko1729/o-minimality/tree/222ed5bd4a13b45f0dd0a6e81e2a80a47bfc39b8/papers/speissegger).

This is an AI-assisted research manuscript with a blank byline. The review records objections, corrections and limits of the formal checks. It is not independent human peer review.

## Results

- **Theorem A** addresses the [sphere correspondence conjecture](https://math.mcmaster.ca/~speisseg/blog/?p=14380) and the [almost regular germ conjecture](https://math.mcmaster.ca/~speisseg/blog/?p=14452) in Speissegger’s March 2022 lectures. One o-minimal expansion defines the full geometric graphs, their scalar endpoint germs and short representatives of all almost regular germs. Arbitrary full scalar intervals can fail.
- **Theorem B** gives joint definability, including the initial data, for maximal solutions of globally subanalytic families of scalar equations with continuously differentiable right sides on open phase fibres.
- **Theorem C** treats a local interpretation of the [2018 proposal](https://arxiv.org/abs/1804.03585). The graphs are partial, with prescribed oriented passages. For each polynomial degree, semialgebraic families of sections detect limit cycles by isolated fixed points. The return graphs use the larger expansion. First hits after arbitrarily many extra circuits can fail to be definable jointly.

[The earlier Dulac paper](https://github.com/agerko1729/o-minimality/blob/add2524669959257b82388c5a0e7d5694039099f/paper/paper.pdf) already treated joint polynomial first returns. Section 1.1 identifies the inputs from that work and the [Hilbert16 exposition](https://hexagonmath.org/2612.02523v1). This work supplies no numerical bound by degree.

## Lean entry points

| Result | Statement | Proof |
| --- | --- | --- |
| Simultaneous theorem | [MethodsClaims](anc/MethodsClaims.lean) | [MethodsProof](anc/MethodsProof.lean) |
| Puiseux reduction | [Cases](anc/PuiseuxQuestion.lean) and [descent](anc/PuiseuxDescentQuestion.lean) | [Reduction](anc/PuiseuxReduction.lean) and [fixed rectangle](anc/PuiseuxFixed.lean) |
| Separate rectangle theorem | [PuiseuxStandaloneQuestion](anc/PuiseuxStandaloneQuestion.lean) | [PuiseuxStandalone](anc/PuiseuxStandalone.lean) |
| Polynomial sections | [AlgebraicQuestion](anc/AlgebraicQuestion.lean) | [AlgebraicProof](anc/AlgebraicProof.lean) |
| Stratification of one analytic field | [StrataQuestion](anc/StrataQuestion.lean) | [StrataProof](anc/StrataProof.lean) |
| Uniform choice and progression | [UniformQuestion](formal/UniformQuestion.lean) · [JointQuestion](formal/JointQuestion.lean) | [UniformProof](formal/UniformProof.lean) · [JointProgression](formal/JointProgression.lean) |
| Unique outgoing cell | [OutgoingQuestion](formal/OutgoingQuestion.lean) | [Analytic](formal/Outgoing.lean) · [Smooth family](formal/OutgoingSmooth.lean) |
| Joint local equations for scalar equations | [WindowsQuestion](formal/WindowsQuestion.lean) | [WindowsProof](formal/WindowsProof.lean) |
| Obstruction to extending the analytic equation across all endpoints | [Example in §8.6](ADVERSARIAL.md) | [AnalyticWindow](checks/AnalyticWindow.lean) |
| Semialgebraic sections in the simultaneous expansion | [ExtensionsQuestion](formal/ExtensionsQuestion.lean) | [Extensions](formal/Extensions.lean) |

The [short Cartesian statement](anc/TwoConjectures.lean) can be read without the proofs. [AppendixClaims](anc/AppendixClaims.lean) includes the polycycle examples. Appendix B separates the archive from the [later proofs and checks](../../docs/Extensions.md). These include Tarski–Seidenberg and a joint choice of sign decompositions for fields on the whole sphere. Section 6.3 gives a separate proof on paper for supplied stratifications. A turning argument shows that every leaf in a regular open two-cell has limiting ends even if a component of the field changes sign there.

This is a separate Lean project pinned to version 4.35.0 and earlier dependency revisions. Building the repository root alone does not check this paper. The [source archive](anc/lean-sources.json) restores 544 project files and records. [The replay script](anc/check_methods.py) compares 39 closed types and checks 105 targets. [Six negative controls](anc/check_method_controls.py) test statement identity. The submission ZIP contains one TeX manuscript and the ancillary sources. The review and the record of the build are separate.

The additional modules under `formal/` and `checks/` are in this repository
and are outside the arXiv ZIP. From the repository root, use

```sh
python scripts/check_extensions.py speissegger --replay
python scripts/check_extensions.py review-speissegger --replay
```
