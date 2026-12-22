# Review of the five papers at 978b6ff

This response follows the [revision assessed](https://github.com/agerko1729/o-minimality/tree/978b6ff2bd7ec45d2815c5459f7ac2cf2cceda7a) and the order of the recommendations on pp. 3–4. Page numbers below refer to the 23-page assessment. For each paper, the [claim guide](Claims.md) links the mathematical statements to their Lean targets and the commands for checking them. The [preceding response](https://github.com/agerko1729/o-minimality/blob/e95717eef53a3b6ad472cfc253372db9aed96f3f/docs/ReviewResponse.md) records the reference corrections and the [Legendre proof merged after the assessed revision](https://github.com/agerko1729/o-minimality/pull/9).

## Review status

| Request | Action |
| --- | --- |
| 1. Find human referees | Open. The three questions below need independent readers. |
| 2. Check sphere proofs from source | [Targeted Linux run and export comparisons](#repository-and-checks). |
| 3. Number the finiteness statements | [Theorems D and E](../papers/speissegger/speissegger-arxiv.pdf#page=1) give the hypotheses and conclusions. |
| 4. Include their proofs in the submission sources | [All four groups](../papers/speissegger/anc/README.txt) ship with an auditor and replay script. |
| 5. Prove the oval bound | [Done in the intervening merge](#algebraic-periods). No period proof or PDF changed in this round. |
| 6. Formalize individual Rolle-leaf costs | [Two theorems](#log-noetherian-and-pfaffian-structures) start from cell estimates. Two deductions remain written. |
| 7. Unify the layout | [Common navigation and commands](Claims.md#individual-replay-commands). The libraries and standalone projects keep their paths for the reasons below. |
| 8. Correct the GitHub description | The [public description](https://github.com/agerko1729/o-minimality) now names global finiteness of limit cycles on the sphere and the subjects of all five papers. |

The papers remain unsigned and AI-assisted. Each gives a [public project contact](https://github.com/agerko1729/o-minimality/issues). No researcher was contacted, and the papers have not been submitted for refereeing in this round. The following questions are particularly important before submission.

- Do the periodic-image, isolation and overlap conventions in Corollary 1.1 and §10.1 of the sphere paper cover the historical questions as understood by specialists in dynamics?
- Does Binyamini intend the derivative dependencies and the partial-graph costs used here for (147)–(148)?
- How much of the argument for the unshifted exponential overlaps the work announced by Bagayoko, Kaplan and Padgett?

## Dulac maps and first returns

**Common domains and formulas (pp. 6–8, 17, 21).** The [closed comparison theorem](../papers/dulac/endpoints/EndpointExpansion.lean) chooses sufficiently small widths and sufficiently large lower thresholds separately for every admissible rule. It covers all further narrowings. In the annulus the signed field extends across the time endpoints. Its agreement with the absolute-value equation on the unit interval suffices for existence and uniqueness of the terminal value there. The [formal language](../papers/dulac/endpoints/EndpointLanguage.lean) includes all total pullbacks by analytic charts coded without endpoint atoms. Each partial graph has a surjective parametrization. Every set definable with parameters in that language is definable in the source structure. The [guide](Proofs.md#which-endpoint-language) explains the direction of this conclusion. Larger preassigned domains and equality of structures remain open.

**Scope and credit.** The comparison leaves the geometric sector hypotheses intact. It does not turn a return theorem for arbitrary inputs in the source structure into a theorem for the smaller expansion. Lemma 5.3 counts at most $2m$ cut times in Lean. Lemma 7.2 counts at most $2m+5$ closed segments in the text. Example 4.1 and Remark 4.3 remain written. The [credits](../CREDITS.md) identify the proposals of Kaiser, Rolin and Speissegger, the Hilbert16 finiteness and passage results and the complement theorem used to obtain o-minimality. Resonant transitions in the Pfaffian closure are a separate question.

## Correspondence maps, germs and families

**Finiteness (pp. 8–9, 17–18, 21).** [Corollary 1.1](../papers/speissegger/compact/CompactQuestion.lean) deals with global tangent vector fields. [Theorem D](../papers/speissegger/analytic-lines/LineQuestion.lean) allows local analytic generators on an arbitrary open cover. On each sphere their transition factors must be continuous and nowhere zero on entire overlaps, including singular points. [Theorem E](../papers/speissegger/cyclicity/CyclicityQuestion.lean) counts whole cycles near compact phase sets in the sphere or plane, with isolation tested in the original domain. Taking one parameter and a limit periodic set gives the local vector-field conjecture. [Kaloshin, §1.1.2](https://arxiv.org/pdf/math/0111053#page=7) credits [Roussarie](https://link.springer.com/chapter/10.1007/BFb0083072). The [global line-field formulation](https://www.wisdom.weizmann.ac.il/~yakov/ftpapers/Book/intro.pdf#page=6) and [Gulkanov’s perturbation-stable generic result](https://arxiv.org/pdf/2612.11525#page=5) are distinguished from the compact vector-field bound.

**Organization and package.** We kept one paper because the same expansion defines first returns, maximal scalar solutions, correspondence maps and almost regular germs. Dynamics readers can go from [page 1](../papers/speissegger/speissegger-arxiv.pdf#page=1) to [§10.1](../papers/speissegger/speissegger-arxiv.pdf#page=38). The [ZIP](../papers/speissegger/speissegger-arxiv.zip) includes all 17 Lean sources and four target lists for the compact, singular line-field, local cyclicity and orientation proofs. The [driver](../papers/speissegger/anc/check_sphere.py) verifies the extracted files, then builds, audits and replays the nine targets. It still needs the pinned dependencies. Package tests check the file inventory, exercise the extracted dry run and reject altered sources and target lists.

The extension to parameter manifolds, general accessible outlets in Corollary 6.5, arbitrary supplied stratifications in Theorem 6.6, the passage from periodic images to oriented circuits in Proposition 10.2 and the assertion near a limit set in Corollary 10.3 still require the text. Neither the explicit cycle count as a function of degree nor stability under perturbation of an arbitrary family is claimed.

## Kneser’s tetration

**Finite depth (pp. 10–11, 18–19, 21).** [Section 6.2](../papers/kneser/paper.pdf) and [KneserFinite.verified](../papers/kneser/jets/KneserFinite.lean) now prove the strict height bound from the Abel hypotheses, sequence limits, jet accuracies and boundary gaps. [Boshernitzan’s exact estimates](https://gdz.sub.uni-goettingen.de/download/pdf/PPN356261603_0030/LOG_0031.pdf#page=11) are proved in [Lean](../papers/kneser/jets/KneserGrowth.lean). Adjoining a graph equation for each reciprocal rate gives a chain of prime ideals. The denominators avoid the relevant minimal primes. This works in one polynomial ring, so there is no common localization left to construct. The [standalone proof of the title theorem](../papers/kneser/lean/CrossCheck/ChallengeProof.lean) continues to use logarithmic descent.

**Priority and limits.** See [Padgett’s Leeds abstract](https://logic.leeds.ac.uk/events/adele-padgett-mcmaster-university/), [Bagayoko’s research statement, §4.1](https://vincentbagayoko.neocities.org/research/research_statement) and the [upstream attribution to Chernikov, Kaplan and Padgett](https://github.com/archernikov/abel-formalization/blob/8edcec87696bda6a7253221a3007da97d1db4b65/README.md). These sources leave priority for the unshifted application unresolved. The sharp cutoff example, one-variable consequence, most of Remark 2.3 and Appendix A are written. The [scan of Kneser, p. 67](https://gdz.sub.uni-goettingen.de/download/pdf/PPN243919689_0187/LOG_0008.pdf#page=13) gives an index range omitting the linear term. Its nonzero coefficient in Appendix A is distinct from the [logarithmic limit in Proposition 8.1](../papers/kneser/supplement/KneserVertex.lean).

## Log-Noetherian and Pfaffian structures

**Individual leaves (pp. 11–13, 20–21).** [Corollary 10.3](../papers/sharp-ln/paper.pdf#page=54) now links to [two formal results](../papers/sharp-ln/leaves/LeafStatement.lean). They construct one filtration on the least expansion closed under individual leaves. At any stage, if the open domain and the incidence relation of the hyperplanes each cost $(F,D)$ with $D>0$, a leaf costs $(F+1,D)$ in that same filtration. The positive-degree version allows nontrivial degree-zero base sets. There is no definable choice of leaves in a family assumed or proved. The [proof guide](SharpPfaffian.md#individual-rolle-leaves) specifies the path and chart conditions.

The proof starts with effective base cell estimates. Deriving these from unary bounds and identifying the leaf expansion with the full Pfaffian closure are written steps. The latter uses [Lion and Speissegger](https://arxiv.org/pdf/math/0602196#page=18) and [Jones and Speissegger](https://math.hawaii.edu/home/jla/140-431-1-PB.pdf#page=2).

**Other claims.** We retain the explicit prefix and partial-graph conventions for [Binyamini’s (146)–(148)](https://arxiv.org/pdf/2405.16963v1). Allowing dependence on later states would admit oscillation. Appendix A separates the existence of a sharp filtration from particular costs. It makes no claim about the author’s intent. The [LN guide](SharpLN.md) distinguishes the sign bound used for Theorem 6.1 from arbitrary chart systems and credits Binyamini, Carmon and Novikov for adjoining exponential under their hypotheses. The reduction in Conjecture 25, the analytic inclusions for Conjectures 29 and 33 and optimality in Proposition 9.1 remain written.

## Algebraic periods

**Theorem 2.4 (pp. 13–14, 20–21).** The assessment predates the [unconditional proof](../papers/sharp-periods/oval-rolle/OvalBound.lean). For each relevant irreducible factor of degree $m$ and positive degree cap $d$, Lean constructs at most $m^2+m(2d-1)$ regular graphs. It handles the vertical factors, exceptional fibres and degenerate cases and sums the counts. Both 107 targets require only the three polynomial degree bounds, for the integral and the two-sheet period respectively. See the [statement, proof and verification record](../papers/sharp-periods/formal/README.md#the-elliptic-integral). The lower examples, optimality and Pfaffian comparison remain written. No further Lean replay was needed.

**Scope and corrections.** The [period theorem](SharpPeriods.md#geometric-periods) uses the single-valued scalar interpretation of [Novikov’s conjecture](https://ims.nus.edu.sg/wp-content/uploads/2025/11/2025_6-Model-Theory-Scientific-Report-v2.pdf#page=44). The cost of finding a diagram for a singular pair is outside the bound. The full application of Saito’s theory, general Lemma 2.2 and the two-chart example remain written. We agree with the corrections to the lift rank (12 in the exceptional example, 14 generically) and the flow derivative reference (4.5). See the [exact rational check](../papers/sharp-periods/checks/check_new.py). The assessment’s numerical experiments and statement counts refer to 978b6ff. We do not treat them as new checks or extend the 110-statement tally to the amended papers.

## Repository and checks

**Layout (pp. 15–17).** The [index by paper](Claims.md) now checks the names and types of the individual supplement targets against their manifests and gives a command for each proof. We kept the two complement libraries. Their imports differ and the [standalone source comparison](../papers/kneser/check_sources.py) requires the fixed files. The [period import list](period-review-imports.txt) already excludes 3,172 modules from the scalar theorem build. Moving the comparison library into another package would require validating new imports and manifests across projects. Putting all the Lean files under one directory per paper would also disrupt the shared base, submission sources and pinned links. This round changes navigation while preserving those boundaries.

**New proof replays.** On Windows x86-64, Lean 4.35.0 compiled the changed modules against existing pinned imports. The [audit](../scripts/AuditAdditions.lean) checked local declarations and transitive dependencies. The [export check](../scripts/check_modules.py) checked named types, proof bodies and allowed axioms. The official kernel accepted all three complete proof exports, including imported dependencies. The axiom policy permits only `propext`, `Classical.choice` and `Quot.sound`.

| Entry | Targets | Local declarations | Visited in audit | Export bytes |
| --- | ---: | ---: | ---: | ---: |
| EndpointExpansion | 7 | 149 | 76,103 | 755,276,038 |
| KneserFinite | 6 | 453 | 44,413 | 292,605,296 |
| LeafCosts | 2 | 367 | 46,474 | 312,435,264 |

[Fresh Ubuntu builds of these three entries](https://github.com/agerko1729/o-minimality/actions/runs/51119444895) at [e5028ee](https://github.com/agerko1729/o-minimality/tree/e5028ee2b14641385ccbfe56d1bf356981001a0a) used the repository commands with the Lake and Mathlib caches disabled. All three kernel replays passed. Each audit count, byte length and SHA-256 digest agreed with Windows. No proof input changed between this run and the cited manuscript commits.

Both platforms gave these SHA-256 digests in target-list order.

~~~text
fa71390f2c706e790736b65796dbdfb7f9e6d44c93de898769bdeb7f7a4ea899  EndpointExpansion.ndjson
cd776d376e443b378630b508dd0afd1be85141894c3fe129e9bb8cbf3edb7424  KneserFinite.ndjson
37e3c03196701425be80db6764818c231cb253e8956b2380253269473ff1ace1  LeafCosts.ndjson
~~~

**Clean Linux build (pp. 16, 22–23).** [Run 51113330678](https://github.com/agerko1729/o-minimality/actions/runs/51113330678) selected only the sphere supplements and scalar window. Revision [628b16b](https://github.com/agerko1729/o-minimality/tree/628b16be31f2685d933d029f3b9135426172ff9d) added the workflow selection. The sphere proof sources, dependency pins, target order and audit are identical to those at the assessed revision. The [line-field job](https://github.com/agerko1729/o-minimality/actions/runs/51113330678/job/157839244246) compiled the proofs of `Speissegger.Appendix.bounded` and `GlobalSections.sphere_mask` from source. It used no substitute axioms. The official kernel accepted all six targets across the three groups. All three digests matched the [Windows records](receipts/2026-12-22-r3/exports.sha256).

| Group | Targets | Visited in audit | SHA-256 prefix |
| --- | ---: | ---: | --- |
| `lines-speissegger` | 1 | 117,850 | `547b964e4f2f` |
| `orientation-speissegger` | 2 | 39,356 | `57fb7bb58a65` |
| `cyclicity-speissegger` | 3 | 117,567 | `30c4e313eb2a` |

These replays used the repository driver. The [package test](../scripts/test_check_extensions.py) separately extracted the submission and checked its sources, target lists and driver in dry-run mode. The three compact-family targets retain their [prior clean replay](CompactExport.md). The other headline proofs were outside the selected builds.

**Scalar-window comparison.** The [clean Ubuntu job](https://github.com/agerko1729/o-minimality/actions/runs/51113330678/job/157839243055) built the three targets in manifest order, passed the kernel replay and reproduced the published digest. Recompiling the example on Windows against the pinned imports gave the same stream. Both have 155,092,523 bytes and 2,878,026 lines. The two SHA-256 values below allow a reader to distinguish a change confined to the first line (exporter metadata) from a change in the proof records.

~~~text
357cd741c965d099353a0032bd813dd079a75328f4e7d4fe79b3f17b4dfed732  whole stream
1443b769367e08b478c25c72f6f5d8f9f925ffeafabaf6d1862f81309fe3d8fe  after line 1
~~~

All six target orders on Windows gave different lengths. None reproduced the reported prefix `ded3babb`, even with variations in metadata, byte order mark, line endings and final newlines. With the manifest order, adding expression metadata also failed to reproduce it. To localize another difference, keep the original stream and use these commands on a POSIX system. They read existing bytes without rebuilding.

~~~sh
s=.lake/review-speissegger.ndjson
wc -lc "$s"
sha256sum "$s"
tail -n +2 "$s" | sha256sum
LC_ALL=C grep '^{"in":' "$s" | sha256sum
tail -n +2 "$s" | LC_ALL=C grep -v '^{"in":' | sha256sum
~~~

The digest of the name records is `e5a7aa11ed45ead605e0927a9319e62624832e53b2ec8ba9d8bee9fa3ba4946e`. That of the other records after line 1 is `0b9f85ec88218a2b4ca542eed83a50b97c301ef19f26de8a4665321b0dd5f65b`. The name records give meaning to references in other records, so neither partial digest can substitute for the complete comparison.

**Differing exports (p. 22).** The [compact-family discrepancy](CompactExport.md) was caused by a stale Windows private proof referring to two deprecated names. The assessment gives only a prefix for the different scalar-window stream and sizes for the two different log-Noetherian and Pfaffian streams. Without those streams we cannot identify the first difference or assign the same cause. We retained the [pinned digests](receipts/2026-12-22-r3/exports.sha256). The [complete Linux build at 923c1cc](https://github.com/agerko1729/o-minimality/actions/runs/51019677502) remains the reference for the unchanged main proofs.
