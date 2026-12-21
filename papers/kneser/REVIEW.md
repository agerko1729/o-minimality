# Review of the Kneser preprint

21 December 2026 · [Version reviewed](https://github.com/agerko1729/o-minimality/tree/222ed5bd4a13b45f0dd0a6e81e2a80a47bfc39b8/papers/kneser) · [Verification of this revision](../../docs/AdversarialReview.md)

## Assessment of the revised manuscript

I found no counterexample to Theorems 1.1–1.3 as stated. I would reject
several tempting readings of them. Three of the objections below give
actual counterexamples to weaker assumptions. The previous manuscript
also gave an obsolete account of what Lean verifies and understated
earlier work. The [revised article](paper.pdf) separates the claims.
This is an AI review. It does not establish priority or substitute for
independent human refereeing.

### Tests of the mathematical claims

| Objection | Resolution in the paper |
| --- | --- |
| In Theorem 1.2, can one choose any analytic seed on the closed interval with the correct endpoint values? | No. The linear seed from $1$ to $e$ has positive slope but gives a corner at every positive integer when propagated. The hypothesis is about the two-sided germs of the propagated function. See Remark 2.3. |
| Can strict increase replace $T'>0$? | No. Composing $T_K$ with $t-\sin(2\pi t)/(2\pi)$ gives an analytic strictly increasing solution whose derivative vanishes precisely at the integers of the domain. This defines an infinite discrete set. See Remark 2.3. |
| Does the argument put all solutions in one o-minimal structure? | Impossible. The agreement set of two distinct normalized solutions and its complement are both unbounded above. The revised argument needs no analyticity. The [new Lean proof](checks/Simultaneous.lean) constructs the definable agreement set from the two partial graphs. |
| Does counting isolated zeros establish o-minimality? Do critical points of the cube parametrization lose zeros? | Section 3 identifies the uniform fibre and complement theorems. The localized algebra is smooth even though the zero-extended restrictions can jump. The graph equations have an invertible Jacobian in the **added** variables. |
| Does the formal induction allow shifted Abel arguments to reach zero? | The [regular-zero statement](lean/AbelFormalization/RestrictedRegularZeroInduction.lean) requires [strict positivity](lean/AbelFormalization/RestrictedAbelJets.lean) throughout the **closed** cylinder. The paper uses a coordinate analytic on the full line. For the graph construction in §3, all arguments are at least one. The revised lower cutoff $1/2$ also satisfies the formal condition, as in [Short/Analytic.lean](lean/Short/Analytic.lean). |
| Can the separation and descent use only the initial power gaps? | No. Set $s_2=\exp(s_1)$ and let $s_1$ diverge. The initial gap holds but the Abel equation and its derivative give two independent exact relations. This contradicts the proposed strict height bound for two indices. The new example in §6.1 explains why §4.3 must also compare different logarithmic depths. |
| Is the descent just an ascending chain of ideals? | The evaluations of the derivatives change, so this shortcut has no justification. Section 6.1 localizes, contracts the **whole** ideal and specializes. Only the coefficient contractions form an ascending chain in §6.2. A separate weight argument needs recurrence of each selected index to stabilize the polynomial. |
| Does the chord construction silently assume a continuous kernel on the closed square, or univalence on the boundary? | Neither is available at the start. The kernel concentrates at the vertices. The endpoint mass and norm bound in §7.3 give a contraction on continuous densities. The disk estimate in §8.1 treats tangential approaches. The count of representatives in §§8.2–8.3 uses both the arc identification and local multiplicity. The truncation estimate does not bound numerical quadrature error. |

### Attribution and formal scope

* [Bonet and Domański, Theorems B and 4.2](https://link.springer.com/article/10.1007/s00020-014-2175-4) give real Abel existence without critical points and describe periodic freedom. The previous bibliography omitted them. [Padgett, Theorem 1.2](https://arxiv.org/pdf/2211.06736#page=2) gives a Hardy field closed under composition. The previous description mentioned only eventual ordering. Neither result by itself gives the assertion about arbitrary quantifiers for this particular solution.
* Section 6 now derives the one-variable bound from [Boshernitzan, pp. 267–268 and 278](https://gdz.sub.uni-goettingen.de/download/pdf/PPN356261603_0030/LOG_0031.pdf#page=11). The main multivariable proof is an adaptation of [Chernikov's formalization](https://github.com/archernikov/abel-formalization/tree/acf1a5a138aa966e1380e4af3100e6c286d00fe6). Its [language](https://github.com/archernikov/abel-formalization/blob/acf1a5a138aa966e1380e4af3100e6c286d00fe6/AbelFormalization/Statement.lean) names the shifted-exponential generator. Analytic coefficients already occur in his proof. Comparison of the 568 files against the pinned Git tree confirms the inventory below.
* Section 3 uses the smooth case of [Ambroży's theorem](https://www.impan.pl/shop/publication/transaction/download/product/85569). The step in §4.2 uses the Khovanskii–Rolle method. The [Leeds abstract](https://logic.leeds.ac.uk/events/adele-padgett-mcmaster-university/) documents the earlier approach using Lion's criterion. [Fu, Theorems 1.1 and 2.8](https://arxiv.org/pdf/2604.03477v2) impose a regularity condition. [Trappmann and Kouznetsov, Criterion 1 and Theorem 5](https://arxiv.org/pdf/1006.3981) already use the same region and a covering condition. The comparison here requires reality and proves uniqueness without imposing coverage on the competitor.
* The original [graph theorem](lean/Short/KneserSpec.lean) alone allows an empty graph. [Realization](lean/Short/UnconditionalStatement.lean) forces existence. In the separate [challenge](lean/CrossCheck/Challenge.lean) the interpretation really uses the zero-extended inverse and all cube restrictions. Free values off the domain of an arbitrary solution in [RealTheorem](lean/Short/FullStatement.lean) are discarded by the language.
* The previous article incorrectly described §9 as outside Lean. The separate [identification theorem](formal/KneserHistoryQuestion.lean) quantifies over normalized branches and uniformizers and proves their existence. Compare [Kneser, pp. 62–66](https://gdz.sub.uni-goettingen.de/download/pdf/PPN243919689_0187/LOG_0008.pdf#page=8). His $c$ is our $\zeta$. His equation (15) selects the branch. The scan uses (16) twice, for the increment $c$ of $\psi$ on p. 64 and the increment $1$ of $\Psi$ on p. 66. Satz 9 calls the second equation (17). The left limit in the preceding paragraph gives the shift $+2$. Reading the domain in his text as the interior of the full cell union is an interpretive step. The Lean theorem proves the interior equality for the specified cells.

### What still needs independent review

The most consequential differences between the written and formal
arguments are the sequence argument in §§4–6, the direct Lie calculation,
the exact leading coefficient at the vertex, and the Jordan separation
argument in §9. The kernel checks the formal routes to the conclusions.
It cannot certify those alternative derivations or historical priority.
The title theorem also has the shorter route through Satz 9 and §§2–6.

The extra Lean check in this revision passed with warnings treated as
errors. Its reported axioms were `propext`, `Classical.choice` and
`Quot.sound`. The [rebuild guide](README.md#rebuild-and-verify)
separates this check and the comparison from the archived kernel runs.
The release sources and receipts are unchanged. The
[source check](check_sources.py) now checks the inventory and all
eight entries of the arXiv ZIP. In tests with simulated changes it
rejected stale TeX, an altered proof bundle, altered challenge and
control records, a changed unpacker or README, and duplicate or
unexpected entries. These are checks of source bytes.

## Archived review of the original release

The rest of this file describes the [earlier edition](https://github.com/agerko1729/o-minimality/tree/3878f8f751fd40c8de61688815cfa2493b5ce8af/papers/kneser).
The statements below about paper-only proofs and the document digests
in the receipts apply to that edition. Four review rounds used AI
sessions of the same underlying model.

### Earlier rounds

1. The article separated the geometric specification proved in Lean from the comparison with Kneser's 1950 construction. It explained the choice of logarithm, passage to arbitrary formulas and the distinction between the sequence index and the stage in the descent.
2. A reviewer challenged a boundary claim for an infinite union of translated cells in §9. The revised argument proves the needed equality of interiors by excluding distant cells locally and applying the open mapping theorem. The reviewer rechecked this argument.
3. New reviewers reexamined the comparison, corrected the discussion of convergence near the closed analytic cube and distinguished the derivative identity from the error in interpolation. A reader checked the revision and a separate reviewer checked the verification evidence.

### Fourth round

Four reviewers read the same frozen manuscript separately. They were asked to find counterexamples, missing implications, unreadable steps and uncredited precedents. A fresh reviewer challenged the mathematical revisions. The attribution reviewer and final reader checked the responses. The [record](checks/round4.json) identifies the initial, intermediate and final TeX files by digest.

| Question | Result and change |
| --- | --- |
| Does the real proof need regularity of the zeros for both height bounds? | The lower bound uses the Jacobian. Proposition 6.5 now gives the upper bound for arbitrary sequence data satisfying convergence, ordering, power gaps and initial jet estimates. The one-variable consequence illustrates this distinction. |
| Can specializing the listed generators lose height? | Yes. Remark 6.2 shows two equations collapsing to one. Contracting the whole ideal retains the missing equation. The proof distinguishes stabilization of the coefficient ideals, of the weight sum and of the polynomial. An example explains the coefficient $1/12$ in the Lie calculation. |
| Is the limit of the integral the integral of the limiting kernel? | At the vertices the kernel tends to zero away from the endpoint but its integral has a nonzero limit. Section 7 states both endpoint rules and the truncation error for exact operator iterates. |
| Can the comparison of the two conformal constructions choose a different inverse branch? | Section 9 identifies the principal logarithm iterates using the Koenigs coordinate and explains which adjacent cells cover the remaining parts of the two half-disks. The additive shift is $+2$. This part is on paper. |
| Can the reader identify the exact Lean input and the proof of each claim? | Section 10 prints the source digest and commands. The [proof guide](lean/PROOF.md) links to the relevant declarations. The proof of uniqueness in Lean uses a removable singularity and the identity theorem at infinity. The extra coefficient evaluation and the one-variable illustration are on paper. |

### Prior work

* **Principal source.** [Artem Chernikov](https://github.com/archernikov/abel-formalization/tree/acf1a5a138aa966e1380e4af3100e6c286d00fe6) proved transexponential o-minimality for a shifted exponential. The proof and supporting Lean library here rely extensively on his work. Section 1 identifies the reductions and algebraic arguments adapted for ordinary exponentiation. The comparison concerns the public formalization. Of the 568 modules under `AbelFormalization`, 515 match that revision up to line endings, 51 carry modification notices and two are additions. See [UPSTREAM.md](lean/UPSTREAM.md) and the [license](lean/LICENSE).
* **Exponential boundedness.** The earlier draft credited van den Dries and Miller with the proof. Their [correction](https://doi.org/10.1007/BF02762093) directs readers to the work of [van den Dries, Macintyre and Marker](https://doi.org/10.1112/S0024610797005437). The article credits the question and the proof separately.
* **Ordinary exponential iteration.** Section 1 discusses [Padgett's joint approach with Bagayoko and Kaplan](https://logic.leeds.ac.uk/events/adele-padgett-mcmaster-university/) using Lion's criterion, and [Fu's conditional result](https://arxiv.org/abs/2604.03477v2) over the analytic-exponential field. Section 2 credits [Szekeres](https://doi.org/10.1017/S1446788700026902) for the periodic reparametrization. The comparison of two solutions and the one-variable illustration in §6 are related to [Boshernitzan's Hardy field and growth results](https://gdz.sub.uni-goettingen.de/download/pdf/PPN356261603_0030/LOG_0031.pdf#page=4). His estimates also imply the one-variable bound.
* **Complex analysis.** The article credits [Kneser's announced vertex expansion](https://gdz.sub.uni-goettingen.de/download/pdf/PPN243919689_0187/LOG_0008.pdf#page=13), [Trappmann and Kouznetsov's uniqueness method](https://arxiv.org/abs/1006.3981), [Kouznetsov's integral approach](https://doi.org/10.1090/S0025-5718-09-02188-7) and [2008 suggestion](https://www.tetrationforum.org/printthread.php?tid=211), and [Paulsen and Cowgill](https://doi.org/10.1007/s10444-017-9524-1). Section 7 solves a linear equation for a common density on the chord and arc by a contraction estimate.

### Verification

The original verification rebuilt all 710 project modules from a source archive in an empty directory using a pinned third-party cache. It checked 17 literal proposition types and audited the dependencies of 49 named theorems. The formal result uses the geometric characterization and the full language in [Challenge.lean](lean/CrossCheck/Challenge.lean).

In the fourth round all 715 Lean files matched the previously verified sources. We recompiled the eight project statement modules, the separate challenge and its proof adapter from the tree prepared for upload. The proof library objects came from the clean build. A transient toolchain read failure during compilation cleared on retry. Both exports were byte-identical to the verified ones.

A separate run from the unpacked portable archive repeated the recursive statement comparison and all three kernel checks without loading project or Mathlib object files. The comparator counts 77,009 declarations. Lean4Lean counts 74,483, grouping constructors and recursors with their inductive types and the four quotient primitives as one. The [replay log](checks/replay.txt) records all four passes. The [original control results](checks/controls.json) show rejection of a different height shift and of interpreting all analytic symbols as zero.
