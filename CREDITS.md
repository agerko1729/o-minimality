# Credits and sources

## Dulac maps and first returns

The [Dulac paper](papers/dulac/paper.pdf) credits questions of Dmitry Novikov as its motivation.
One concerns simultaneous o-minimality for individual analytic Dulac maps.
The other concerns graphs in which the coefficients of a polynomial field vary
along with the inlet coordinate. Theorems 1.1 and 1.2 specify the singularities,
domains and section coordinates covered here. Earlier public proposals
include [Kaiser, Rolin and Speissegger](https://arxiv.org/pdf/math/0612745#page=2)
and [Speissegger's 2010 lectures](https://gtm.imj-prg.fr/Speissegger-10.pdf#page=7).
See the [review of priority and scope](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/dulac/REVIEW.md#priority-and-remaining-risk).

### Mathematical and formal sources

| Contribution | Sources and attribution |
| --- | --- |
| Finiteness, projection counting and endpoint equations | [OpenAI, *Uniform bounds for planar polynomial limit cycles*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/uniform-bounds-for-planar-polynomial-limit-cycles-September-24-2026/uniform-bounds-for-planar-polynomial-limit-cycles-September-24-2026.pdf), especially Theorems 5.7 and 11.2. The main text uses the formulations in [*Uniform finiteness of limit cycles of planar polynomial vector fields*](https://github.com/agerko1729/hilbert-16-uniform/blob/b415e7ba0ec3fc30b65fb2a4bc1564c7a0f9f2b2/paper/H16-journal-article.pdf), especially Theorems 3.10, 10.3 and 13.1 and Proposition 4.34. |
| Formal finiteness and passage theorems | [Hilbert16](https://github.com/agerko1729/hilbert-16-uniform/tree/b415e7ba0ec3fc30b65fb2a4bc1564c7a0f9f2b2), maintained by Alex Gerko. Its [source record](https://github.com/agerko1729/hilbert-16-uniform/blob/b415e7ba0ec3fc30b65fb2a4bc1564c7a0f9f2b2/formalization.yaml) identifies a private anonymous 944-page manuscript as the source formalized using OpenAI Codex. The public preprint and the exposition have different numbering and scope. The private manuscript is unnecessary for building this project. |
| O-minimality of the common expansion | [A. J. Wilkie's complement theorem](https://doi.org/10.1007/s000290050052). A substantial part of the Lean proof adapts the [Abel project](https://github.com/archernikov/abel-formalization/tree/e5c3d233c4bd4220ec3b8e52a05ff6e42c2ef3a3) of Artem Chernikov, Elliot Kaplan and Adele Padgett, including arguments of Jean-Yves Charbonnel and Steve Maxwell. See the [mathematical sources and history of the credit](Wilkie/NOTICE.md) and the [map of 234 adapted files](Wilkie/FILES.md). |
| Analytic preparation, flows and plane dynamics | Alex Gerko's [Dulac library](https://github.com/agerko1729/dulac-finiteness/tree/ee7e4436647001309c77e6c2b99fa5a13893dc97) supplies 15 [locally adapted modules](DulacOmin/Vendor/NOTICE.md). Hilbert16 in turn includes 31 modules from [an earlier Dulac revision](https://github.com/agerko1729/dulac-finiteness/tree/a907dbd98ab35dcbb78eade4029bd3110484548b). The analytic flow and passage code draws on Gerko's [FourCycles library](https://github.com/agerko1729/hilbert-16-quadratic). |
| Separation and winding | [A. G. Khovanskii's planar Rolle argument](https://www.math.utoronto.ca/askold/1984-Sib_mat-zj-3English.pdf), [Heinz Hopf's turning and chord argument](https://www.numdam.org/item/CM_1935__2__50_0/) and the [Dulac turning proof](https://github.com/agerko1729/hilbert-16-uniform/blob/b415e7ba0ec3fc30b65fb2a4bc1564c7a0f9f2b2/Dulac/Dynamics/Turning.lean). [Rado Kirov's Jordan curve formalization](https://github.com/rkirov/jordan_pick/tree/7905cd4c75038b823a8204e5474996905dd50800) follows [Ryuji Maehara's proof](https://doi.org/10.1080/00029890.1984.11971517). |
| Analytic resolution in Theorem 8.2 | [Ilyashenko, introduction, item 7](https://doi.org/10.1070/RM1985v040n06ABEH003701) states the resolution theorem and credits [Ivar Bendixson](https://doi.org/10.1007/BF02403068), [Freddy Dumortier](https://doi.org/10.1016/0022-0396%2877%2990136-X) and [Jean-François Mattei and Robert Moussu](https://doi.org/10.24033/asens.1393). The original Lean proof takes geometric resolution as input. The [later proof](papers/dulac/formal/AnalyticSaddle.lean) uses monotone passages and the orbital chart. |
| Proof infrastructure | The [Lean](https://lean-lang.org/) and [Mathlib](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679) developers and contributors. All transitive Lake revisions are in the [manifest](lake-manifest.json). |

For the earlier component estimates see
[Gabrielov, Corollary 1](https://doi.org/10.1007/BF01075680) and
[Bierstone and Milman, Theorem 3.14](https://doi.org/10.1007/BF02699126).
[Khovanskii’s proof of Theorem 3](https://www.math.toronto.edu/~askold/1984-Faa-2-english.pdf)
uses critical points to count on Pfaffian manifolds.
The source papers also discuss
[Ilyashenko and Yakovenko's work on polycycle matching](https://doi.org/10.1090/trans2/165/02).

[Kaiser, Rolin and Speissegger, Proposition 8.1](https://arxiv.org/pdf/math/0612745#page=46)
prove joint definability of transitions and polycycle returns in analytic
unfoldings with fixed nonresonant linear parts, common one-sided domains in
fixed charts and analytic connecting maps.
[Rolin, Sanz and Schäfke](https://doi.org/10.1112/plms/pdm016)
discuss Euler's equation and credit earlier examples of incompatible expansions to
[Rolin, Speissegger and Wilkie](https://eprints.maths.manchester.ac.uk/934/).
[Speissegger’s antiderivative corollary](https://arxiv.org/pdf/math/9710220#page=1)
and the linear integrating factor give the full passage in the Euler example.
For the other distinctions among transition graphs, individual leaves and
Hardy fields see §1.2 of the paper.

### Work in this repository

The [proof guide](docs/Proofs.md) explains how the inputs above yield both
o-minimality results. The additional developments include a language with
symbols for physical first-hit graphs, recovery of trajectories by tangency
with fixed parameters, joint first returns and an index argument with
transverse corners. The Lean examples include the power law at a
linear saddle, recovery of the exponential at a saddle-node, a family
in which two equilibria coalesce and the rotating focus.

Besides the two sets of adapted modules listed above, the subdivision,
rescaling, finite boundary decomposition, analytic event times, time changes,
crossing, angle and compactness arguments use earlier Hilbert16 and Dulac
proofs. See the source references in `DulacOmin/`. The
[audit script](Audit.lean) adapts Gerko's traversal of proof dependencies.
[OpenAI Codex](https://openai.com/codex/) was used extensively to develop
the arguments, write Lean proofs, merge and revise the manuscripts and
perform the three [internal reviews](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/docs/Review.md). Attribution of a
question or a source does not imply review or endorsement of this work.

## Correspondence maps and almost regular germs

The [sphere paper](papers/speissegger/speissegger-arxiv.pdf) builds on
OpenAI’s isolated-zero results, the Hilbert16 exposition and the Dulac
project. Section 1 and the [archived internal AI assessment](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/speissegger/ADVERSARIAL.md) trace the
original conjectures, identify earlier results on transitions and germs,
and distinguish the new claims. The [Lean guide](papers/speissegger/anc/README.txt)
gives pinned revisions and the location of the upstream notices in the
source archive. Appendix B describes the use of OpenAI Codex.

The [Global Finiteness Conjecture](https://www.wisdom.weizmann.ac.il/~yakov/ftpapers/Book/intro.pdf#page=6)
in Ilyashenko and Yakovenko concerns line fields with singularities.
[Kaloshin, §1.1.2](https://arxiv.org/pdf/math/0111053#page=5) attributes
both the global and [local finiteness conjectures](https://arxiv.org/pdf/math/0111053#page=7) to
[Roussarie](https://link.springer.com/chapter/10.1007/BFb0083072).
Theorem D treats the global question. Theorem E implies local
finiteness for vector fields near a limit periodic set.
Corollary 1.1 treats vector fields as in
[Problem V](https://www.fieldsinstitute.ca/programs/scientific/08-09/o-minimal/geometry/Yakovenko.pdf#page=90).
[Gulkanov, Theorem B](https://arxiv.org/pdf/2612.11525#page=5) gives
a perturbation-stable bound on an open dense class of smooth families.
Corollary 1.1 covers all jointly analytic families over a compact parameter
set and asserts no stability under perturbation of the family.
Section 10.1 gives the additional argument for line fields and the
connection to [finite cyclicity](https://arxiv.org/pdf/1106.0857#page=2).
For the underlying geometric construction see
[Dolich and Speissegger, §5](https://arxiv.org/pdf/math/0603052#page=20).
For globally subanalytic scalar equations whose slope is independent of
the unknown solution, [Cluckers and Miller's parametric integration theorem](https://arxiv.org/pdf/0911.4373#page=3)
already gives joint definability. Section 10.2 distinguishes the
[classification of limit periodic sets up to homeomorphism](https://arxiv.org/pdf/1702.04965#page=2)
from the order of visits in the limiting path. Definability of a Hausdorff
limit of graphs uses [van den Dries, Theorem 3.1](https://cuvillier.de/get/ebook/3812/9783865375575.pdf#page=181).

## Kneser's tetration

The shifted-exponential proof is due to **Artem Chernikov, Elliot Kaplan
and Adele Padgett**. The [upstream author statement of 19 December 2026](https://github.com/archernikov/abel-formalization/blob/8edcec87696bda6a7253221a3007da97d1db4b65/README.md)
credits all three and identifies a private manuscript as the source.
[Padgett's 2022 Fields Institute slides](https://www.fields.utoronto.ca/talk-media/1/51/88/slides.pdf#page=2)
state the goal of o-minimality with Kneser's function, restricted analytic
functions and the exponential explicitly.
[Padgett’s seminar abstract](https://logic.leeds.ac.uk/events/adele-padgett-mcmaster-university/)
describes an approach via Lion’s criterion with Vincent Bagayoko and
Elliot Kaplan. [Bagayoko’s research statement, §4.1](https://vincentbagayoko.neocities.org/research/research_statement)
identifies Kneser’s solution as a candidate and gives related embedding
conjectures. The extent of overlap with the joint work is unresolved.
The [standalone Lean project](papers/kneser/README.md) adapts the
[public formalization at an earlier revision](https://github.com/archernikov/abel-formalization/tree/acf1a5a138aa966e1380e4af3100e6c286d00fe6).
It has its own copy of the supporting library
and its own pinned dependencies. See the [list of modified sources](papers/kneser/lean/UPSTREAM.md)
and the [discussion of prior work and the review](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/kneser/REVIEW.md).
The finite proof in §6.2 uses
[Michael Boshernitzan's estimates for iterated logarithmic derivatives](https://gdz.sub.uni-goettingen.de/download/pdf/PPN356261603_0030/LOG_0031.pdf#page=11).
Its [algebraic height count](papers/kneser/checks/Simultaneous/Height.lean)
adapts the saturation argument of the Abel project. The
[finite-depth theorem](papers/kneser/jets/KneserFinite.lean) uses
[exact growth estimates](papers/kneser/jets/KneserGrowth.lean) and
[polynomial relations for reciprocals](papers/kneser/jets/KneserGraphHeight.lean).
The counterexample
in §A.1 uses [Carleman approximation with interpolation by Manne, Wold and Øvrelid](https://doi.org/10.1007/s00208-010-0605-4).
The uniqueness argument in §A.2 uses [Shimizu's spherical-area method](https://doi.org/10.3792/pia/1195581551)
and compares the growth test for periodic functions in [Mejdi, Theorem 3.5](https://zenodo.org/records/21994940).
Section A.3 checks the series on [Kneser's final page](https://gdz.sub.uni-goettingen.de/download/pdf/PPN243919689_0187/LOG_0008.pdf#page=13).
For the one-sided Fourier series relating the two coordinates, see
[Sheldon Levenstein](https://tetrationforum.org/showthread.php?tid=487)
and [William Paulsen](https://doi.org/10.1007/s10444-018-9615-7).
Section 1 also points to [Unal's preprint on finite Julia systems](https://zenodo.org/records/25332789).
Sections 1 and 10 of the [paper](papers/kneser/paper.pdf) describe the
mathematical and formal contributions and the use of OpenAI Codex.

## Log-Noetherian and Pfaffian structures

The [paper](papers/sharp-ln/README.md) addresses [Binyamini's Conjecture 4](https://arxiv.org/pdf/2405.16963#page=8).
Section 1.5 explains which versions of [Conjectures 25, 29 and 33 of Binyamini and Novikov](https://doi.org/10.4171/ICM2022/117) follow.
It uses Binyamini's log-Noetherian presentation formats and the
[sharp filtrations and decomposition results of Binyamini, Novikov and Zak](https://arxiv.org/abs/2209.10972).
[Grimm and van Vliet, (2.26)–(2.28)](https://research-portal.uu.nl/ws/portalfiles/portal/267272824/JHEP06_2025_215.pdf#page=14)
proposed costs for one triangular extension. Once the log-Noetherian
base admits sharp cell decomposition, [Carmon, Corollaries 2.8 and 3.5](https://arxiv.org/abs/2604.06144)
and [Binyamini, Carmon and Novikov, Theorem 1.4](https://arxiv.org/html/2609.20668v1#S1.SS2)
give sharpness after adjoining full exponential. Appendix A.1 gives the
deduction and explains why it leaves the original graph costs to be proved.

Section 9.4 uses [McCallum, Parusiński and Păunescu's proof of Lazard's method](https://arxiv.org/pdf/1607.00264#page=11)
and the [iteration method of Davenport and Heintz](https://doi.org/10.1016/S0747-7171%2888%2980004-X)
to bound the number of components sharply in the polynomial case.
[Grimm, Appendix A.2](https://arxiv.org/html/2612.15655v1#A1.SS2) discusses the conjecture and its consequences.
The [leaf cost proof](docs/SharpPfaffian.md#individual-rolle-leaves)
quantifies [Speissegger’s induction, Theorem 2.6](https://arxiv.org/pdf/math/9710220#page=8).
Corollary 10.3 identifies the closure using [Lion and Speissegger, Proposition 3.6](https://arxiv.org/pdf/math/0602196#page=18)
and [Jones and Speissegger's generation theorem](https://math.hawaii.edu/home/jla/140-431-1-PB.pdf#page=2).
For the earlier component and recursive topological bounds on Rolle leaves,
see [Fratarcangeli](https://doi.org/10.4064/fm198-3-3) and
[Fornasiero and Servi](https://doi.org/10.1215/ijm/1369841803).
The [archived internal AI assessment](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-ln/REVIEW.md) compares the original costs and
the estimates shared with the period paper. The [LN](docs/SharpLN.md#sources)
and [Pfaffian](docs/SharpPfaffian.md) proof guides give the formal sources.
[SharpLNAudit.lean](SharpLNAudit.lean) adapts the traversal in
[Audit.lean](Audit.lean), originating in Alex Gerko's
[Hilbert16 audit](https://github.com/agerko1729/hilbert-16-uniform/blob/b415e7ba0ec3fc30b65fb2a4bc1564c7a0f9f2b2/scripts/Audit.lean) under 0BSD.

## Algebraic periods

The [paper](papers/sharp-periods/README.md) addresses the scalar branch
interpretation of [Novikov's conjecture on sharp o-minimality for periods and Abelian integrals](https://ims.nus.edu.sg/wp-content/uploads/2025/11/2025_6-Model-Theory-Scientific-Report-v2.pdf#page=44).
[Bakker and Mullane, Corollary 1.3](https://arxiv.org/pdf/2201.02144#page=2)
already prove definability of scalar periods over absolute cycles for smooth
projective families. The theorems on [pure](https://arxiv.org/abs/1810.04801)
and [mixed period maps](https://arxiv.org/abs/2006.12403) concern flags in
arithmetic quotients. [Binyamini, Theorem 22 and Proposition 52](https://arxiv.org/pdf/2405.16963v1#page=42)
gives effective local format bounds from connection data and global
definability of flat sections under the stated monodromy hypotheses.
Proposition 2.1 of the periods paper follows from the [companion theorem](papers/sharp-ln/paper.pdf#page=3).
[Commelin, Habegger and Huber](https://arxiv.org/abs/2007.08280v4) give a volume description of exponential periods. The separate task in §4 is to bound graph costs from a description of
the period family.

The [archived internal AI assessment](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/REVIEW.md#earlier-work) also compares
quantitative bounds for planar Abelian integrals, parameter integration,
local monodromy and the role of Saito's mixed Hodge modules.
The Pfaffian estimate for the Legendre oval uses the Riccati substitution
discussed by [Bianconi](https://arxiv.org/pdf/1611.06090#page=10) and
[Khovanskii's Pfaffian bound](https://www.math.purdue.edu/~gabriea/GV02.pdf#page=6).
The smaller component bound for the oval in Theorem 2.4 uses
[Gavrilov and Iliev's comparison with a nonvanishing solution](https://www.math.univ-toulouse.fr/~gavrilov/publications/45.pdf#page=6).
[Gasull, Li, Llibre and Zhang](https://msp.org/pjm/2002/202-2/pjm-v202-n2-p06-s.pdf#page=3)
already gave upper and interpolation bounds for tests linear in two
complete elliptic integrals.
For the separate argument via differential forms with bounded poles, see the archived
[comparison with Scheiblechner, Atiyah–Bott–Gårding, and Dimca–Sticlaru](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/REVIEW.md#why-separate-bounds-on-crossing-poles-can-give-the-wrong-cohomology).
It distinguishes a smooth divisor from the intersections of its components.
The real example on the cost of rational coefficients is a variant of
[the Euler example of Binyamini, Novikov and Yakovenko](https://arxiv.org/pdf/1108.1847#page=6).
The [Lean proof guide](docs/SharpPeriods.md) identifies the shared
analytic estimates and the formal scope of the geometric comparison.

## Supplementary proofs

OpenAI Codex developed the [supplementary Lean proofs and checks](docs/Extensions.md)
using the papers and earlier formalizations in this repository. The sharp
filtration results build on the [SharpLN proof and its source notes](docs/SharpLN.md).
The [Kneser comparison](papers/kneser/formal/README.md) uses the geometric
coordinate from the separate proof project. The [December 21 review](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/docs/AdversarialReview.md)
records the further contributions to all five manuscripts and the new Lean checks.

## Licenses

- [0BSD](LICENSE) covers the original project software. The [Dulac notice](DulacOmin/Vendor/NOTICE.md) retains the upstream 0BSD terms.
- [Apache 2.0](Wilkie/LICENSE) covers `Wilkie/` and `Wilkie.lean`.
- [Apache 2.0](papers/kneser/lean/LICENSE) covers the separate proof project under `papers/kneser/lean/`.
- External packages retain their own licenses. The software licenses do not grant a license to the manuscripts or to other cited publications.

In the [Kneser submission](papers/kneser/arxiv-source.zip),
`anc/Challenge.lean` is the standalone project's
[`CrossCheck/Challenge.lean`](papers/kneser/lean/CrossCheck/Challenge.lean).
`anc/LICENSE.txt` copies that project's license. The payload in
`anc/sources.json` includes `LICENSE` and the original
[upstream inventory](papers/kneser/lean/UPSTREAM.md).

The [correspondence submission](papers/speissegger/speissegger-arxiv.zip)
contains the visible [ancillary files](papers/speissegger/anc/).
In the [submission ZIP](papers/speissegger/speissegger-arxiv.zip), `checks/third-party.txt` reproduces
the [Apache, Wilkie and Dulac notices](papers/speissegger/lean/THIRD-PARTY.txt). The embedded `lean/lakefile.toml`
refers to Wilkie and Dulac through a pinned external dependency.
The [package reader](papers/speissegger/checks/check_package.py)
can display a named file from this payload. In both ZIPs, `main.tex`
is the manuscript.
