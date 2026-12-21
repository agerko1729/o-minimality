# O-minimality

An expansion of the real field is **o-minimal** if every subset of the line
definable in it is a finite union of points and intervals. Which functions
and relations can we add while preserving this property? How does the
complexity of a defining formula bound the number of connected components?

## Papers and proof status

These are AI-assisted research preprints. Each has a Lean formalization.
The hypotheses, constructions and proofs sometimes differ between the
text and Lean. The [December 21 review and verification record](docs/AdversarialReview.md)
links to the objections, revisions and new proofs for each paper.
The [second reading](docs/AdversarialReview.md#second-reading-of-the-five-manuscripts)
and [source guide](CREDITS.md) identify the closest earlier results,
the arguments shared between papers and the adapted Lean proofs.
Independent human peer review is pending. Each simultaneous result below
has its own scope. There is no assertion of one o-minimal expansion
containing the generators of all five papers.

| Paper (PDF) | Manuscript on GitHub | Lean verification |
| --- | --- | --- |
| [Dulac maps and first returns](papers/dulac/paper.pdf) | [Guide](papers/dulac/README.md) | [Theorems 1.1 and 1.2](docs/Verification.md) · [Theorem 8.2 without resolution](papers/speissegger/formal/SaddleCheck.lean) |
| [Correspondence maps and almost regular germs](papers/speissegger/speissegger-arxiv.pdf) | [Guide](papers/speissegger/README.md) | [Original checks](papers/speissegger/verification.txt) · [Joint stratification, progression and semialgebraic sections](papers/speissegger/formal/ExtensionsQuestion.lean) |
| [Kneser’s tetration](papers/kneser/paper.pdf) | [Guide](papers/kneser/README.md) | [Main theorem](papers/kneser/lean/PROOF.md) · [Comparison with the original construction](papers/kneser/formal/README.md) |
| [Log-Noetherian and Pfaffian structures](papers/sharp-ln/paper.pdf) | [Guide](papers/sharp-ln/README.md) | [Pfaffian Theorem 1.1](docs/SharpPfaffian.md) · [LN-exponential Theorem 1.2](docs/SharpLN.md) |
| [Algebraic period functions](papers/sharp-periods/paper.pdf) | [Guide](papers/sharp-periods/README.md) | [Period Theorem 1.1](docs/SharpPeriods.md) · [Proof guide](papers/sharp-periods/formal/README.md) |

## Dulac maps and first returns

[PDF](papers/dulac/paper.pdf) · [LaTeX](papers/dulac/paper.tex) · [Lean theorems](DulacOmin/Theorems.lean) · [Proofs and build instructions](papers/dulac/README.md)

For an analytic planar field, fix a saddle sector and analytic inlet and
outlet arcs. One o-minimal expansion defines the resulting first-hit germs
at hyperbolic saddles and isolated saddle-nodes. For local polynomial
passages the coefficients and the starting point can vary jointly. In each
fixed degree the same expansion defines regular first returns to connected
definable sets and detects which periodic orbits are limit cycles.

Theorems 1.1 and 1.2 address questions of Dmitry Novikov and an
[earlier programme of Kaiser, Rolin and Speissegger](https://arxiv.org/pdf/math/0612745#page=2).
The Lean proof uses a second construction of the expansion.
Appendix A.1 shows that for compatible choices of domains this
expansion defines every endpoint named by the first construction.
The converse is open here.
A [supplementary proof](papers/speissegger/formal/AnalyticSaddle.lean)
of Theorem 8.2 handles analytic topological saddles directly from an orbital
chart, in that formal expansion. It needs no planar resolution.
[Linear counterexamples](papers/dulac/checks/DisconnectedReturn.lean)
show that two fixed open transverse segments can defeat joint
definability as the field varies. When **both** the field and the target
are fixed, [even a disconnected target works](papers/dulac/checks/DisconnectedReturn/Fixed.lean).
Section 7.3 characterizes the families for which returns with a mark
are jointly definable. A mark is any point on the returning segment.
Varying it recovers the whole trace.

## Correspondence maps and almost regular germs

[PDF](papers/speissegger/speissegger-arxiv.pdf) · [LaTeX](papers/speissegger/main.tex) · [Lean statement](papers/speissegger/anc/MethodsClaims.lean) · [Proofs and build instructions](papers/speissegger/README.md)

Theorem A addresses two conjectures from Speissegger’s 2022 lectures.
One o-minimal expansion defines the full geometric correspondence graphs
of analytic fields on the sphere, their scalar endpoint germs and short
representatives of all almost regular germs. Theorem B gives joint
definability of maximal solutions in the parameters and initial data
for globally subanalytic scalar equations with continuously differentiable
right sides on open phase fibres. Theorem C gives a **local** version
of the 2018 proposal. Extra turns between distinct sections can destroy
joint definability.

For cycles in **one globally subanalytic family**, [Proposition 10.2](papers/speissegger/speissegger-arxiv.pdf#page=36)
gives a common Lipschitz bound when parametrizing each oriented circuit
once around. Some subsequence converges to a definable loop, which may
retrace parts of its image. Bounded polynomial degree suffices. With
unbounded degree the cycles can converge to a circle while their lengths
tend to infinity, even when the spherical fields converge smoothly.

[Appendix B](papers/speissegger/speissegger-arxiv.pdf#page=42)
and the [review](papers/speissegger/ADVERSARIAL.md) explain the scope of the
archived Lean proofs. The [supplement](docs/Extensions.md) proves
uniform stratification, joint progression on the sphere and real
Tarski–Seidenberg. For scalar ODEs, one jointly definable equation
is analytic in the endpoints on a window for an open phase region
with fiberwise thin complement. [A piecewise polynomial slope](papers/speissegger/checks/AnalyticWindow.lean)
shows why one cannot always use the entire phase domain. The polynomial
sections are semialgebraic jointly in the coefficients and section coordinates.

## Kneser’s tetration

[PDF](papers/kneser/paper.pdf) · [LaTeX](papers/kneser/paper.tex) · [Lean statement](papers/kneser/lean/CrossCheck/Challenge.lean) · [Proofs and build instructions](papers/kneser/README.md)

Adding Kneser’s real base-$e$ tetration on $(-2,\infty)$ to the real field
with restricted analytic functions and unrestricted exponentiation preserves
o-minimality. The proof adapts the shifted-exponential argument of
[Artem Chernikov, Elliot Kaplan and Adele Padgett](https://github.com/archernikov/abel-formalization/blob/8edcec87696bda6a7253221a3007da97d1db4b65/README.md).

For a shorter proof of the height bound, go from (6.1) to §6.5.
Using Boshernitzan's logarithmic derivatives, it gives a sharp finite
cutoff on the comparisons of growth rates. The
[height count](papers/kneser/checks/Simultaneous/Height.lean) is in Lean.
The construction of the new variables and the cutoff example are on paper.

**Lean verifies existence, uniqueness and o-minimality** for the function
specified by the geometry of Kneser’s region. The
[supplementary identification](papers/kneser/formal/KneserHistoryQuestion.lean)
connects the normalized logarithmic construction in §9 to this function.
The preservation result for other eligible normalized solutions applies
individually. [Two distinct solutions](papers/kneser/checks/Simultaneous.lean)
cannot both be definable in the same o-minimal expansion. Section
8.5 gives a [counterexample](papers/kneser/REVIEW.md#can-the-two-edge-images-certify-univalence)
to testing injectivity on the chord alone. [Section 8.6](papers/kneser/REVIEW.md#a-repair-for-this-particular-region)
proves uniqueness from a uniform bound on interior preimages and the
two endpoint limits. [Section 9.3](papers/kneser/REVIEW.md#is-the-index-range-on-knesers-last-page-possible)
corrects the summation range of Kneser's vertex series. It uses that
series to prove uniqueness from interior injectivity alone, retaining
holomorphy at the edges and the edge equation. These arguments
are outside Lean.

## Sharp o-minimality for log-Noetherian and Pfaffian structures

[PDF](papers/sharp-ln/paper.pdf) · [LaTeX](papers/sharp-ln/paper.tex) · [Review and examples](papers/sharp-ln/README.md) · [LN proof and audit](docs/SharpLN.md)

The [SharpPfaffian proof](docs/SharpPfaffian.md) establishes **Theorem 1.1**
for the analytic Pfaffian extension of the LN structure. The derivative
rules use only the indicated prefixes and need be defined only at the
attained arguments. A single filtration has sharp cylindrical cell
decomposition and a component bound $(D+2)^{e(F)}$. The exponent is
primitive recursive in the format. Original LN graphs receive their
degree-one charges. A family of Pfaffian presentations receives the same
charges under the paper's common cost bound. The [new proof of
Proposition 11.1](papers/sharp-ln/checks/MixedRows.lean) allows a
separate choice of rule type at each row.

The [SharpLN proof](SharpLN/MainTheorem.lean) establishes **Theorem 1.2**
for LN graphs with unrestricted exponentiation. [Section 11.1](papers/sharp-ln/paper.pdf#page=53)
shows how much already follows from earlier work once the LN base has
sharp cell decomposition. Recovering the original graph costs takes
a separate argument. The
[scalar example](papers/sharp-ln/README.md#scalar-equations-in-lean)
shows why a charge on just a small restriction of each derivative rule
cannot give a uniform bound for an entire family.
For expressions built solely from polynomial equations, [§9.4](papers/sharp-ln/REVIEW.md#can-the-component-polynomial-have-small-degree)
gives the optimal degree $2^{F-1}$ of the component bound on the line.
The lower bound applies to every sharp filtration.

[Corollary 10.3](papers/sharp-ln/REVIEW.md#does-the-full-pfaffian-closure-have-sharp-costs)
extends effective sharpness to the full Pfaffian closure of an
effectively sharply o-minimal structure. In one filtration, if the
open domain and the incidence set of a $C^1$ hyperplane distribution
each cost $(F,D)$ with $D\ge1$, every individual Rolle leaf costs
$(F+1,D)$. The exponent calculation and the corollary are written
arguments outside Lean.

## Sharp o-minimality for algebraic periods

[PDF](papers/sharp-periods/paper.pdf) · [LaTeX](papers/sharp-periods/paper.tex) · [Review and examples](papers/sharp-periods/README.md) · [Bounds calculator](papers/sharp-periods/checks/period_bounds.py)

[Theorem 1.1](papers/sharp-periods/formal/PeriodTheorem11.lean)
proves effective sharp o-minimality and cell decomposition for
single-valued scalar periods of algebraic pairs on semialgebraic
domains. The marked subfamily is closed in the total space.
The stratum in the Lean theorem supports stable integral transport
and the algebraic realization must be regular. Section 3.4 gives
the [weaker rational hypotheses](papers/sharp-periods/REVIEW.md#what-if-only-the-rational-fiber-cohomology-is-stable)
under which the same sets are definable. Path independence
concerns the observed scalar values. The same sharp filtration gives the stated
[graph and zero bounds](docs/SharpPeriods.md#realized-periods)
for smooth absolute periods, smooth relative periods, supplied
diagrams and absolutely convergent parameter integrals of real-valued
semialgebraic functions. Finding a suitable diagram or stratification
from raw singular equations has no stated cost.

The [deduction after Proposition 2.1](papers/sharp-periods/paper.pdf#page=8)
shows how the preceding paper gives the required analytic bound. The
period-specific estimates in §4 start from the description of the
fibers and forms. The [elliptic example](papers/sharp-periods/checks/ScopeCheck.lean)
has format at most 11 and degree at most $4d+8$ when the
substitution and weight polynomials have degree at most $d\ge1$.
The [estimate in Appendix D](papers/sharp-periods/REVIEW.md#what-is-the-price-of-the-smaller-degree)
bypasses the large exponent of the general filtration. For a test of
degree $r$, the zero set on the fixed oval graph has at most
$6r^2+(9d-8)r+2d-1$ components. For $r\ge1$ the worst-case
order $dr+r^2$ is optimal. This argument is outside Lean.

The [geometric comparison](docs/SharpPeriods.md#geometric-periods)
constructs the regular algebraic Gauss–Manin bundle on each smooth
Betti stratum, including for singular pairs. All regular realizations
of the same rational perverse system yield the same scalar graphs.
For prescribed Betti data, Lean proves an [equivalence of categories](papers/sharp-periods/formal/PeriodMixedEquivalence/README.md)
and a [criterion on meromorphic arcs](papers/sharp-periods/formal/PeriodHodgeArcs/README.md)
for constructing the filtered bundle.

The [mixed Hodge results](docs/SharpPeriods.md#intrinsic-filtrations)
include all cohomological degrees on algebraic curve pairs and
a rank criterion for relative degree one in arbitrary dimension.
Lean proves [boundary admissibility](docs/SharpPeriods.md#boundary-admissibility)
for several geometric families and characterizes the disc conditions
for graded-polarized variations satisfying the smooth-stratum
comparison conditions. Existence of Saito’s canonical mixed direct
images for arbitrary pairs remains open in Lean.

[Adjoining triangular differential systems](docs/SharpPeriods.md#triangular-systems-over-periods)
preserves effective sharpness and the period bounds. The construction
of strata and diagrams for general singular pairs is qualitative.
Optimal graph bounds remain open.

## Builds, sources and licenses

The [root Lake project](docs/Verification.md) builds the Dulac,
LN-exponential, Pfaffian, Legendre and partition proofs. The
[supplementary checks](docs/Extensions.md) build and audit the additional
results for each paper.
[Kneser’s proof](papers/kneser/README.md#rebuild-and-verify) and
[the proofs of Speissegger’s conjectures](papers/speissegger/anc/README.txt)
have separate builds.

OpenAI Codex assisted with the manuscripts, proofs and internal reviews.
See the [credits and licenses](CREDITS.md) for sources, pinned revisions and
software terms. The software licenses do not cover the manuscripts.
