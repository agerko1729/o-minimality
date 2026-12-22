# O-minimality of $\mathbb R_{\mathrm{an},\exp}$ with Kneser's tetration

[PDF](paper.pdf) · [LaTeX](paper.tex) · [Lean guide](lean/PROOF.md) · [Review response](../../docs/ReviewResponse.md#knesers-tetration)

Adjoin Kneser's real base-$e$ tetration on $(-2,\infty)$ to the ordered real field with unrestricted exponentiation and all restricted analytic functions. **Every definable subset of the line is a finite union of points and intervals**, even with quantifiers and arbitrary real parameters. [Padgett](https://www.fields.utoronto.ca/talk-media/1/51/88/slides.pdf#page=2) posed this o-minimality question. The paper does not establish quantifier elimination in her language.

## What is proved where

* **Preservation (§§2–6).** The result holds for any one solution of $T(0)=1$, $T(t+1)=e^{T(t)}$ on $t>-2$ that is analytic with positive derivative near $[0,1]$. Remark 2.3 explains why both sides of each endpoint matter. [No o-minimal structure can define two distinct such solutions](checks/Simultaneous.lean).
* **Shortest proof of the title theorem.** Read §§2–6 and apply [Kneser's Satz 9 and the normalization just above it](https://gdz.sub.uni-goettingen.de/download/pdf/PPN243919689_0187/LOG_0008.pdf#page=12). Section 6.2 uses Boshernitzan's growth estimates. [Lean checks the height inequality](checks/Simultaneous/Height.lean) given the scales and a common localization. The [jet supplement](#finite-depths-and-perturbed-jets) proves the maximal-depth test and stability under jet perturbations. The change of variables, exact estimates and optimality example are on paper. The [proof guide](lean/PROOF.md) links the longer descent used in Lean.
* **Identifying Kneser's function (§§7–9).** An integral equation constructs the Abel map between the vertical chord and its exponential image, omitting both fixed points. The [comparison with Kneser's construction](formal/README.md) gives $\Psi(1)=2$ and $T_K(t)=\Psi^{-1}(t+2)$. The reader must compare [the formal specification](formal/KneserHistoryQuestion.lean) with [Kneser's German text](https://gdz.sub.uni-goettingen.de/download/pdf/PPN243919689_0187/LOG_0008.pdf#page=8).
* **Uniqueness tests on paper (Appendix A).** For normalized holomorphic maps satisfying the edge equation, interior injectivity suffices. So does a uniform bound on interior preimages together with the two prescribed chord limits. The [chord tests of Trappmann and Kouznetsov](https://mizugadro.mydns.jp/PAPERS/2011uniabel.pdf#page=7) alone fail. Their uniqueness theorem under Criterion 1 is unaffected. Proposition A.3 proves convergence of the vertex series and computes the nonzero linear coefficient omitted by [Kneser’s index range on p. 67](https://gdz.sub.uni-goettingen.de/download/pdf/PPN243919689_0187/LOG_0008.pdf#page=13). The [vertex supplement](#exact-vertex-limit) proves Proposition 8.1 in Lean.

[`KneserChallenge.verified`](lean/CrossCheck/ChallengeProof.lean) proves the [independently stated theorem](lean/CrossCheck/Challenge.lean) using [`Short.Kneser.realization`](lean/Short.lean). Lean establishes existence and uniqueness under the geometric specification and covers both the partial graph and the function set to zero outside its domain. Section 10 explains the scope of each check.

## Rebuild and verify

### Paper

Run `pdflatex -no-shell-escape -halt-on-error paper.tex` three times in `papers/kneser`. The [arXiv ZIP](arxiv-source.zip) contains the manuscript as `main.tex` and the standalone Lean sources in `anc/`.

### Standalone Lean project

The frozen comparison checks two old platform-specific scripts by hash. The restore flag supplies their original bytes from the archive in ignored files. Neither script is run.

Use Git, Python 3.9+, [Lean 4.35.0](lean/lean-toolchain), the [pinned dependencies](lean/lake-manifest.json), `leanexport`, `leanchecker`, `lean4lean` and `nanoda_bin`. Start at the repository root in a fresh checkout. Preserve the supplied line endings and unset `LEAN_PATH` and `LEAN_SRC_PATH`. For limited memory, set `LEAN_NUM_THREADS` to 1 or 2 before building.

~~~sh
cd papers/kneser
python check_sources.py --restore-helpers
cd lean
python CrossCheck/cache.py
lake --no-cache --fail-fast build Short
lake env python CrossCheck/crosscheck.py --expect-release
lake env python CrossCheck/controls.py
~~~

`check_sources.py` checks package integrity. The [proof check](checks/checked.json) compares 17 theorem types with statements compiled in isolation, audits 49 targets and runs three kernels. It permits only `propext`, `Classical.choice` and `Quot.sound`. Omit `--expect-release` to allow platform-dependent export hashes while retaining the proof checks. Both [negative controls](checks/controls.json) must fail comparison. Results appear in `lean/.lake/crosscheck` and `lean/.lake/controls`.

### Finite depths and perturbed jets

[This supplement](jets/KneserJets.lean) covers two steps of §6.2 for real sequences. It imports only Mathlib and uses the same pin as the standalone project.

- `boundary_suffices` proves that for two finite logarithm towers of sequences tending to infinity, checking power gaps on the last row and column suffices for all depth pairs.
- `Expr.derivative` verifies the formal derivative under the Taylor coefficient rule. `verified` starts with polynomially bounded exact coefficients, bounds of the form $u^k e^{-u}$ on the errors, a nonzero first coefficient with polynomially bounded reciprocal, and the exact growth bands $cU_j\le q_j\le C U_j^2$ where $u,U_j\to\infty$. At any fixed depth the perturbed rates retain these bands up to constants and have errors of the same form with possibly larger exponents. The proof derives nonvanishing on a tail for every denominator and transfers power gaps through the bands. No perturbed coefficient is differentiated.

Boshernitzan’s estimates for the exact rates, the interpolation estimates on the input coefficients and the Laurent substitutions remain written. The supplement is independent of [the height count](checks/Simultaneous/Height.lean) and the archived proof. From the repository root run

~~~sh
python scripts/check_modules.py KneserJets
~~~

### Exact vertex limit

[KneserVertex.Statement](supplement/KneserVertex.lean) asserts existence of a normalized map with the [region data](lean/Short/RegionStatement.lean). For **every** such map, it asserts the limit $F(z)/\log(1/|z-\zeta|)\to-1/\zeta$ within the tile, edges included, and divergence of the imaginary part to opposite infinities at its two vertices (Proposition 8.1). Integrating the imaginary part of the regular kernel supplies the endpoint density $\pi i/\zeta$. The argument then uses the [sector and global limits](lean/Short/UnivalenceDivergence.lean) and [uniqueness](lean/Short/RegionUnique.lean). Proposition A.3 gives the distinct coefficient of the linear term in the convergent series. That result remains on paper.

This module is outside the ZIP and the 49-target comparison. From the repository root run

~~~sh
python scripts/check_modules.py KneserVertex
~~~

For either supplement the [module driver](../../scripts/check_modules.py) works inside the separately pinned project. It builds the necessary imports, [audits](../../scripts/AuditAdditions.lean) the [jet](jets/targets.txt) or [vertex](supplement/targets.txt) targets and their dependencies, then rechecks the new module with the official kernel. That recheck trusts compiled imports. For a full dependency replay after building, run `lake env leanchecker --fresh KneserVertex` or `lake env leanchecker --fresh KneserJets` in `papers/kneser/lean`.

### Repository checks

These modules are outside the ZIP. Return to the repository root and use Python 3.11+ with the [root dependencies](../../lake-manifest.json).

~~~sh
python scripts/check_extensions.py kneser --replay
python scripts/check_extensions.py review-kneser --replay
~~~

The first command checks [the historical identification](formal/README.md). The second checks [seven targets](checks/targets.txt) on simultaneous definability, the logarithm branch and the finite height bound. Both replay the exports with `leanchecker`. See the [verification record](../../docs/receipts/e59218c/checks.md).

## Sources and status

The model-theoretic proof adapts the work of [Artem Chernikov, Elliot Kaplan and Adele Padgett](https://github.com/archernikov/abel-formalization/blob/8edcec87696bda6a7253221a3007da97d1db4b65/README.md) for $x\mapsto e^x-1$. Their manuscript is private. The comparison uses their [public Lean development](https://github.com/archernikov/abel-formalization/tree/acf1a5a138aa966e1380e4af3100e6c286d00fe6). The [file inventory](lean/UPSTREAM.md) retains the source attribution to Chernikov and lists the adaptations. The [Apache 2.0 license](lean/LICENSE) covers the Lean code.

This unsigned preprint used OpenAI Codex for mathematics, formalization, writing and review. It awaits independent human refereeing.
