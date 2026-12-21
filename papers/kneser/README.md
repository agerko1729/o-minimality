# O-minimality of $\mathbb R_{\mathrm{an},\exp}$ with Kneser's tetration

[Preprint (PDF)](paper.pdf) · [LaTeX](paper.tex) · [Lean statement](lean/CrossCheck/Challenge.lean) · [Proof guide](lean/PROOF.md) · [Review and prior work](REVIEW.md)

**Theorem.** Adjoin Kneser's real base-$e$ tetration on $(-2,\infty)$ to the ordered real field with unrestricted $\exp$ and every restricted analytic function of every finite arity. Every subset of the line definable in this expansion, allowing arbitrary first-order quantifiers and real parameters, is a finite union of intervals and points.

## What is proved where

* **Preservation.** Sections 2–6 work with any one solution of $T(0)=1$ and $T(t+1)=e^{T(t)}$ on $t>-2$ that is analytic with positive derivative near $[0,1]$. These sections and [Kneser's Satz 9 with its preceding normalization](https://gdz.sub.uni-goettingen.de/download/pdf/PPN243919689_0187/LOG_0008.pdf#page=12) give the shortest route to the title theorem. Remark 2.3 gives examples showing why the two-sided endpoint germs and freedom from critical points matter.
* **Choosing a proof of the height bound.** For a shorter route go from the definitions through (6.1) to §6.5. Boshernitzan's logarithmic derivatives give a finite list of growth rates. The cutoff at depth zero is sharp. A [new Lean proof](checks/Simultaneous/Height.lean) checks the height count given the scales and the common localization. The change of variables and jet estimates are on paper. Sections 6.1–6.4 give the descent argument closer to that in the original Lean proof.
* **Existence and uniqueness.** Sections 7–8 construct a holomorphic Abel map on the region between the vertical chord and its exponential image. The two fixed points are omitted. The normalized map is unique among holomorphic injections that are real on the real segment and satisfy the edge equation. Section 8.5 tests [the proposed conditions on the chord](https://mizugadro.mydns.jp/PAPERS/2011uniabel.pdf#page=7). Even with a positive derivative on the real interval, these conditions allow an arbitrary repeated real value at an interior point and its conjugate. Section 8.6 removes the reality condition for an injection. A uniform bound on interior preimages together with the two endpoint limits also suffices. Both §8.5 and §8.6 are outside Lean.
* **Historical identity.** Sections 9.1–9.2 and the [separate Lean comparison](formal/README.md) identify the normalized construction with the geometric solution. In Kneser's normalization $\Psi(1)=2$ and $T_K(t)=\Psi^{-1}(t+2)$. The correspondence between the [specifications in Lean](formal/KneserHistoryQuestion.lean) and the [printed German source](https://gdz.sub.uni-goettingen.de/download/pdf/PPN243919689_0187/LOG_0008.pdf#page=8) is an interpretive step.
* **Kneser's vertex series.** [Section 9.3](REVIEW.md#is-the-index-range-on-knesers-last-page-possible) proves convergence with two independent nonnegative indices. The printed range excludes a necessary linear term. For a normalized holomorphic competitor satisfying the edge identity, interior injectivity alone suffices. Both results are outside Lean.
* **Lean.** [KneserChallenge.verified](lean/CrossCheck/ChallengeProof.lean) proves the [separately defined statement](lean/CrossCheck/Challenge.lean) with no external mathematical hypotheses. It uses [Short.Kneser.realization](lean/Short.lean). Lean proves existence and uniqueness for the geometric specification and covers both the partial graph and the total function set to zero off its domain. Section 10 details the differences from the paper.

**One solution at a time.** Any two normalized solutions agree at the
integers in their domain. From a single disagreement, injectivity of
the exponential gives arbitrarily large disagreements. An o-minimal
structure therefore cannot define both partial graphs unless they
coincide. [A short Lean proof](checks/Simultaneous.lean) uses only
the recurrence, normalization and the first-order hypotheses.

## Rebuild and verify

This is a separate Lake project. The root build does not include it. Use Git, Python 3.9+ and [Lean 4.35.0](lean/lean-toolchain) with the [pinned packages](lean/lake-manifest.json). Verification uses `leanexport`, `leanchecker`, `lean4lean` and `nanoda_bin`. Start in a fresh checkout without inherited `LEAN_PATH` or `LEAN_SRC_PATH`.

From the repository root run

~~~sh
cd papers/kneser
python check_sources.py
cd lean
python CrossCheck/cache.py
lake --no-cache --fail-fast build Short
lake env python CrossCheck/crosscheck.py --expect-release
lake env python CrossCheck/controls.py
~~~

The first Python command compares the TeX, source bundle and verification records with the arXiv package and checks the source digest printed in the paper. It does not check the proof. Keep the shipped line endings. The cache command obtains pinned third-party dependencies. The build compiles 710 project modules. On a machine with limited memory, set `LEAN_NUM_THREADS=1` or `2` before building.

The cross-check recompiles the statement modules in isolation, exports the proof, compares the theorem types and runs all three kernels. It allows only `propext`, `Classical.choice` and `Quot.sound`. The strict flag also requires the original two export hashes to match. Export bytes may vary with platform and tools. Without the flag, the comparison and kernel checks still run, and `project_exports.matches_release` records the hash comparisons. The controls deliberately change the normalization and the interpretation of the analytic symbols. Both changes must be rejected. Results go to `lean/.lake/crosscheck` and `lean/.lake/controls`.

[Original verification](checks/checked.json) · [Negative controls](checks/controls.json) · [Fourth-round checks](checks/round4.json)

The comparison, the obstruction to adjoining two solutions, the logarithm branch tests and the finite height count are separate
from that release and its 49 checked targets. From the **repository root**,
with the root project's dependencies and Python 3.11 or later, run

~~~sh
python scripts/check_extensions.py kneser --replay
python scripts/check_extensions.py review-kneser --replay
~~~

The first command replays the comparison with the default kernel. The
second replays the [seven additional targets](checks/targets.txt). For the branch tests, compare the hypotheses with [`Linearizes`](formal/KneserHistoryQuestion.lean) and the [proof of injectivity](formal/KneserKoenigs.lean).

To compile the article, run `pdflatex -no-shell-escape -halt-on-error paper.tex` three times in this directory. No Lean build is needed to read or compile the paper. The [arXiv source ZIP](arxiv-source.zip) contains the current TeX as `main.tex` and the original proof sources in `anc/`. The two additional checks above are in this repository. The document hashes in `checks/round4.json` describe the [earlier edition](https://github.com/agerko1729/o-minimality/tree/3878f8f751fd40c8de61688815cfa2493b5ce8af/papers/kneser).

## Sources and status

The model-theoretic proof adapts the argument of **Artem Chernikov, Elliot Kaplan and Adele Padgett** for $x\mapsto e^x-1$. The [public Lean revision used here](https://github.com/archernikov/abel-formalization/tree/acf1a5a138aa966e1380e4af3100e6c286d00fe6) credited Chernikov alone. The [December 19, 2026 authorship statement](https://github.com/archernikov/abel-formalization/blob/8edcec87696bda6a7253221a3007da97d1db4b65/README.md) names all three authors and describes the underlying manuscript as private. The comparison is with the public code. The [release inventory](lean/UPSTREAM.md) lists the modified files and retains the earlier attribution. The Lean project carries the [Apache 2.0 license](lean/LICENSE). The software licenses do not apply to the paper.

This is an unsigned research preprint. OpenAI Codex assisted with the mathematics, formalization, writing and [review](REVIEW.md). There has been no independent human refereeing.
