# Algebraic periods in Lean

[Guides by topic](../papers/sharp-periods/formal/README.md#guides-by-topic) · [Module index](../papers/sharp-periods/formal/guides/modules.md) · [Verification](#verification)

[`SharpPeriods.theorem11 : SharpPeriods.Theorem11`](../papers/sharp-periods/formal/PeriodTheorem11.lean)
is the closed Lean statement of [Theorem 1.1](../papers/sharp-periods/paper.tex).
The real field with geometric scalar period graphs admits an
effectively sharp filtration and effective sharp cell decomposition.
In that filtration the [graph and zero bounds](#realized-periods)
hold for the three period presentations and for absolutely convergent
parameter integrals of real-valued semialgebraic functions. The
theorem takes no realization, resolution, nilpotence or mixed
Hodge hypothesis as input. The conditions on an individual
generator and on a presentation with a specified cost are
different. In particular, there is no uniform bound here for
constructing a diagram from equations for a singular pair.

## Reading the theorem

The [claims and checks](Claims.md#algebraic-periods) distinguish the
formal estimates from the [explicit oval count](../papers/sharp-periods/paper.pdf#page=9)
and the [classical use of Saito](../papers/sharp-periods/paper.pdf#page=16).
Four links explain the quantifiers in the closed theorem.

1. [`GeometricScalar.language`](../papers/sharp-periods/formal/PeriodGeometricScalar/Graphs.lean)
   labels every scalar generator of arity $n$ by $(n,1)$.
   These labels select the **language**. They give no uniform
   sharp format or degree. Even a point fiber can have the
   section $t(t-1)\cdots(t-r)$ for arbitrarily large $r$.
2. [`Common.Restricted` and `Common.Sharp`](../papers/sharp-periods/formal/PeriodCommon/Restricted.lean)
   require both definability in that language and a rescaled
   analytic cost to retain a charge. The final filtration
   exhausts exactly the sets definable with real parameters.
3. [`FullConclusion`](../papers/sharp-periods/formal/PeriodLocalPeriods/Results.lean#L235)
   chooses one filtration `B` and one component exponent `G`
   **before** the presentation, the class or the test polynomial.
   [`Realized.Results`](../papers/sharp-periods/formal/PeriodRealized/Estimates.lean)
   then gives estimates with both `periodFormat` and
   `Counts.upper 630`. The compatibility statement concerns
   the same definable sets and the same costs. It makes no
   uniqueness claim for `B`.
4. [`Review.geometric_legendre`](../papers/sharp-periods/checks/ScopeCheck.lean)
   retains the whole of `Theorem11`. Its second conjunct gives
   the cost $(11,4d+8)$ of Proposition 2.3 for **every** `B,G`
   satisfying `Common.Sharp Rper B G`. The semialgebraic integral
   criterion provides membership of the Legendre graph in the
   geometric expansion. `Review.legendre_positive` checks that
   for $p=X$, $q=1$ this graph has a positive value over every
   $0<v<1$. `Review.legendre_zero_bound` gives the component
   bound $(4d+r+10)^e$ for a degree-$r$ polynomial test on
   this period. A single $e$ works for all $d\ge1$, both
   polynomials $p,q$ of degree at most $d$, and all tests and $r$.
   The [commands below](#verification) also check these examples.
   The separate [arithmetic proof](../papers/sharp-periods/oval/Oval.lean)
   checks the degree and factor totals in Theorem 2.4 and computes 107 and
   2,358,251. Its `Inputs` must still be proved for the actual polynomial
   test curve. The [one-interval comparison](../papers/sharp-periods/oval-rolle/RolleComparison.lean)
   uses the actual integral, its Picard–Fuchs equation and Rolle's theorem.
   It gives at most two more intersections than zeros of the residual
   when those zeros are finite. For a residual that vanishes throughout,
   the intersection set is the whole interval or has at most one point.
   [Affine Bézout](../papers/sharp-periods/oval-rolle/PlaneBezout.lean)
   and `LegendreComparison.critical` bound the points $Q=Q_y=0$ of
   a nonvertical irreducible factor $Q$. `certificate` proves the
   numerator formula and its degree. `pieces` bounds the total
   across supplied disjoint regular graphs of $Q$ by
   $m(5d+3m-5)+2k$ for $k$ graphs when $Q$ does not divide that
   numerator. In the divisible case each graph gives at most one component.
   Constructing and counting the graphs, assembling the global count,
   optimality and the Pfaffian comparison remain on paper.
   See the [hypotheses and check command](../papers/sharp-periods/formal/README.md#the-elliptic-integral).

The [comparison on a geometric stratum](#geometric-periods) constructs
the regular algebraic differential module used by the scalar theorem.
See [intrinsic scheme periods](#intrinsic-scheme-periods) for what
integration of completed forms gives on the original pair.
[Mixed Hodge comparison](#mixed-hodge-data) raises two further questions.
Does the geometry determine [intrinsic filtrations](#intrinsic-filtrations)?
Does the resulting variation satisfy [boundary admissibility](#boundary-admissibility)?

## Geometric periods

Start with a finite-type complex algebraic pair $p:X\to S$,
$i:Z\hookrightarrow X$, restricted to a smooth stratum of pure
complex dimension $d$, and fix a degree $k$. Write

$$
K = Rp_*\operatorname{Cone}(\mathbb Q_X\to i_*\mathbb Q_Z)[-1].
$$

Lean uses the [rational relative direct image](../papers/sharp-periods/formal/guides/comparison.md#periodrelativebettirealization).
On the smooth stratum, the perverse layer in degree $k+d$ is
$H^k(K)[d]$. Its stalk in ordinary degree $-d$ is the relative
cohomology of the fiber. The perverse t-structure here is for
locally constant cohomology on one stratum. The direct image is
formed **after** restricting the pair. The proof needs no base
change assertion for nonproper direct images across strata.

* A [pair on a stratum](../papers/sharp-periods/formal/PeriodGeometricPeriods/Image.lean)
  carries [Betti stability](../papers/sharp-periods/formal/PeriodRelativeBettiLocal/Stable.lean).
  Local topological products suffice. The other criterion tests
  integral relative homology over small neighborhoods and pulled-back
  paths. Lean constructs a [finite frontier partition](../papers/sharp-periods/formal/PeriodRelativeBettiRealization/Strata.lean)
  satisfying stability simultaneously for all degrees of any finite
  list of pairs. The total space and the closed part can be singular.
* [`PerversePeriods.canonical`](../papers/sharp-periods/formal/PeriodRelativeBettiRealization/Canonical.lean)
  constructs an algebraic flat bundle with the full left action of
  differential operators, regular singular also at infinity. Its
  [analytic de Rham complex](../papers/sharp-periods/formal/guides/comparison.md#periodanalyticdr),
  shifted by $d$, realizes the complexification of the rational
  perverse layer. This works on the **entire given stratum**.
* A [generator](../papers/sharp-periods/formal/PeriodGeometricScalar/Graphs.lean)
  evaluates one algebraic section against an initial complex homology
  class transported along paths in a semialgebraic domain. The value
  is a single-valued complex scalar. The class can have monodromy.
  Inputs use real and imaginary parts in an affine chart. The output
  has two real coordinates. Lean tests path independence of the
  values on the domain itself. On a lower-dimensional domain this
  need not test equality as analytic germs in the ambient space.
  [Flat cycles on cells](../papers/sharp-periods/formal/guides/periods.md#periodgeometricscalar)
  already give the same definable sets.
* [`GeometricLanguage.verified`](../papers/sharp-periods/formal/PeriodGeometricLanguage/Theorem.lean)
  proves equality of the **individual scalar generators** for the
  constructed bundle and for all regular realizations. This also
  holds for any selection of at least one such realization per pair
  on each allowed stratum. Allowing tuples, semialgebraic parameter
  maps or the ordinary cohomological shift gives the same
  **definable sets** with real parameters. The same sharp
  filtration works in each case.

[Locally trivial smooth affine families](../papers/sharp-periods/formal/guides/periods.md#periodgeometricproducts)
alone suffice. Require a topological product of the entire pair over
each small neighborhood, restrict to smooth affine morphisms with
affine base, and take the marking empty. The resulting smaller
language defines exactly the same sets as `Rper`. Any filtration satisfying
`Common.Sharp` works unchanged in either language, with the same
rescaled analytic costs. Thus allowing homological
stability in place of local products does not affect Theorem 1.1.

[Intrinsic sections](../papers/sharp-periods/formal/guides/hodge.md#periodmixedlanguage)
of the local de Rham sheaf give precisely those smooth absolute
generators. Keeping them and adding any collection of individual
regular geometric periods preserves the same definable sets and
bounds. This includes any selection of mixed realizations with
specified Betti data, even if some singular pairs have none in the
selection.

### How the comparison is proved

1. [Finite smooth affine hypercovers](../papers/sharp-periods/formal/guides/comparison.md#perioddiagramcover)
   resolve the relative diagrams through any prescribed degree.
   [Descent](../papers/sharp-periods/formal/guides/comparison.md#perioddiagramstack)
   compares their homology, pairings and transport with those of
   the actual fibers. For the smooth terms, Stokes' formula gives
   the [Gauss–Manin equations](../papers/sharp-periods/formal/guides/comparison.md#periodalgebraicbundletransport)
   for periods of algebraic forms.
2. [Arithmetic of the equations](../papers/sharp-periods/formal/guides/periods.md#perioddiagramkatz)
   gives global nilpotence, regularity and rational exponents on
   curve tests. [Extension and gluing](../papers/sharp-periods/formal/guides/periods.md#periodgeometricglobal)
   produce an algebraic bundle everywhere on the prescribed stratum.
   Any two regular realizations have a unique algebraic isomorphism
   that commutes with their Betti comparisons. It matches all periods.
3. On suitable strata [the cohomology of the smooth diagram](../papers/sharp-periods/formal/guides/comparison.md#periodalgebraicbundlehypercover)
   realizes every algebraic section. Lean also treats the [original
   completed forms](../papers/sharp-periods/formal/guides/comparison.md#periodalgebraicbundlecovariant)
   and [smooth pairs](../papers/sharp-periods/formal/guides/comparison.md#periodalgebraicbundleintrinsic).
   [`GeometricIntegrals.verified`](../papers/sharp-periods/formal/guides/periods.md#periodgeometricintegrals)
   expresses scalar periods piecewise by integration on the diagrams.
   Conversely, explicit [sphere periods](../papers/sharp-periods/formal/PeriodGeometricDirect/Spheres.lean)
   recover semialgebraic integrals. This proves equality of the
   definable sets and transfers the single simultaneous filtration.

The construction is qualitative for arbitrary singular input. It
supplies no numerical estimate for finding a stratification, resolution
or diagram from the equations of a singular pair. In the quantitative
statement any diagram, cover, cocycle and cuts are part of the input.

### Base change and the original sections

For [proper maps and open restrictions](../papers/sharp-periods/formal/guides/comparison.md#periodrelativebettibasechange)
the rational and complex relative direct images commute with base
change. For proper maps this identifies the perverse layer of the
restricted original image. For a finite family of general maps there
is a common dense open with universal comparison. There is also a
criterion in terms of specialization on stalks. The punctured
affine line gives a counterexample at the missing point to arbitrary
base change for a nonproper map. All assertions about perverse
cohomology here use the t-structure on the smooth stratum.

The [long exact sequence](../papers/sharp-periods/formal/guides/comparison.md#periodrelativebettiexact)
compares the relative, ambient and closed-part systems, including
their connecting maps. On suitable strata it is exact on the
algebraic bundle stalks and on sections over affine opens.

For a separated projection, the [original completed relative
cohomology sheaf](../papers/sharp-periods/formal/guides/comparison.md#periodalgebraicbundleactualsections)
maps horizontally to the regular realizations on one partition for
all degrees. Even on a singular or unstable base, the [common
kernel](../papers/sharp-periods/formal/guides/comparison.md#periodalgebraicbundleactualkernel)
consists precisely of the sections whose periods vanish on every
fiber. Neither the kernel nor the resulting image up to canonical
isomorphism depends on the partition. On restricted families the
comparison is an isomorphism for [smooth pairs](../papers/sharp-periods/formal/guides/comparison.md#periodalgebraicbundleintrinsic)
and for families admitting [supported affine covers](../papers/sharp-periods/formal/guides/comparison.md#periodalgebraicbundlesupportedatlas),
including [weighted cone families](../papers/sharp-periods/formal/guides/comparison.md#periodalgebraicbundletower).
For a general singular pair the isomorphism uses a smooth
hypercover. Bijectivity for the original completed complex of
every such pair is not asserted.

### Mixed Hodge data

[Section 3.4 of the manuscript](../papers/sharp-periods/paper.tex) defines
the de Rham bundle by the underlying left differential module of
a smooth mixed Hodge module. Lean constructs the regular realization
directly. [Full faithfulness](../papers/sharp-periods/formal/guides/hodge.md#periodperversemorphisms)
identifies morphisms of the complexified rational perverse layers
with algebraic maps linear for the full left actions. Such a map
descends to the rational layer exactly when it preserves the rational
Betti spaces at every complex point.

* [Equivalence of categories](../papers/sharp-periods/formal/guides/hodge.md#periodmixedequivalence)
  holds on a fixed smooth base with a common shift and weight
  indexing. On one side are the relative rational Betti systems
  with the realizable graded-polarized mixed data specified below.
  On the other are their regular algebraic realizations with the
  filtered left action and rational data. The inverse constructs
  both filtrations on the canonical bundle. The unit is the unique
  filtered isomorphism inducing the identity on the rational
  system. [Reading back](../papers/sharp-periods/formal/guides/hodge.md#periodmixedlanguage)
  recovers exactly the prescribed data.
* **Which flags can be realized?** The increasing [rational weight
  spaces](../papers/sharp-periods/formal/guides/hodge.md#periodhodgeweights)
  must be parallel. On algebraic charts the decreasing [Hodge
  spaces](../papers/sharp-periods/formal/guides/hodge.md#periodhodgeflags)
  must be holomorphic. They must satisfy Griffiths transversality
  and extend projectively on [every meromorphic arc](../papers/sharp-periods/formal/guides/hodge.md#periodhodgearcs).
  For holomorphic subspaces the extension condition is equivalent
  to definability of the ratios of their Plücker coordinates
  in the auxiliary structure. The arc test
  requires no definability input. [Finite ramification](../papers/sharp-periods/formal/guides/hodge.md#periodhodgeroots)
  yields all the branches used to prove sufficiency. Given the
  rational pure Hodge structures on the weight quotients with
  flat polarizations, these conditions are necessary and sufficient.
* [Opposedness on the grades](../papers/sharp-periods/formal/guides/hodge.md#periodmixedflags)
  forces local constancy of the dimensions of all intersections
  $W_i\cap F^p$. The steps induced on a quotient have the expected
  sections on every affine open. The [weight quotients](../papers/sharp-periods/formal/guides/hodge.md#periodrationalhodge)
  inherit full lattices. Rational maps preserving the two flags
  have unique algebraic lifts. They are strict on
  [Betti fibers](../papers/sharp-periods/formal/guides/hodge.md#periodmixedstrictness),
  [scheme stalks and affine sections](../papers/sharp-periods/formal/guides/hodge.md#periodmixedstalks),
  also for the intersections and the induced filtration. The
  [canonical comparison](../papers/sharp-periods/formal/guides/hodge.md#periodmixedglobal)
  respects the specified polarizations and the lattice.
* [At a noncritical zero](../papers/sharp-periods/formal/guides/boundary.md#periodtransversebetti)
  of a regular function, suppose the coefficient system is locally
  constant **across** the zero divisor. Normalized analytic nearby
  cycles then agree with restriction shifted by $d-1$.
  The comparison with the supported algebraic grade detects the
  specified filtrations. Every deck translation acts trivially on
  these nearby cycles and the vanishing-cycle cone is zero.
  The extension hypothesis matters even for $g(t)=t$. The
  anti-invariant line for $u^2=t$ on the punctured disc has
  monodromy $-1$ despite $dg(0)\ne 0$.
* [Degree zero](../papers/sharp-periods/formal/guides/hodge.md#periodfinitehodge)
  has a constructed rational polarized structure of type $(0,0)$ for
  arbitrary pairs. Finite monodromy also permits a polarized structure
  of a single type. In higher degrees that construction makes no
  identification with the geometric Hodge filtration.
* [Borel monodromy](../papers/sharp-periods/formal/guides/hodge.md#periodhodgedecomposition)
  applies to a given integral variation with polarized weight grades.
  Independently, [geometric monodromy](../papers/sharp-periods/formal/guides/comparison.md#periodrelativebettimonodromy)
  satisfies $(T^{e(r)}-1)^r=0$ at algebraic punctures on the
  rank-$r$ relative system, where $e(r)$ is the least common multiple
  of the positive $m$ with $\varphi(m)\le r$. This holds on integral
  cycles modulo torsion and on rational and complex coefficients.
  [The disc theorem](../papers/sharp-periods/formal/guides/comparison.md#periodrelativebettidisc)
  also works for a meromorphic germ or a holomorphic disc in
  the ambient base, after shrinking to the puncture. With
  torsion subgroup of order $t$, the integral bound uses
  $t!\,e(r)$ and nilpotence exponent $r+1$.

The scalar period theorem uses the rational object, the regular left
module and their analytic identification. It is independent of the
additional filtered theory below. In particular, the open existence
problems in that theory are **not hypotheses of** `SharpPeriods.theorem11`.

### Intrinsic filtrations

The [mixed comparison entry](../papers/sharp-periods/formal/guides/hodge.md#periodsaitoresults)
collects the closed theorems. Here a pair $(X,Y)$ is a separated
finite-type complex scheme with an algebraic closed marking. The
filtrations act on actual relative Betti cohomology. Rationality is
relative to its integral lattice, and graded polarizability concerns
the weight quotients.

| Scope | Result in Lean |
| --- | --- |
| Degree zero, arbitrary pairs | [Effective structure of weight zero](../papers/sharp-periods/formal/guides/deligne.md#perioddelignedegreezero), integral polarization and admissibility over a stable smooth base. |
| All degrees, $\dim X\le 1$ | [Functorial mixed structures](../papers/sharp-periods/formal/guides/deligne.md#perioddelignecurves) uniquely characterized by the component and logarithmic-period comparisons. The scheme may be singular, reducible, noncompact or nonreduced. The marking may contain whole components. |
| Degree one, arbitrary dimension | [Intrinsic candidate flags and exact existence criterion](../papers/sharp-periods/formal/guides/curves.md#periodcurvepullbacks). The equality below is proved for [products of curves](../papers/sharp-periods/formal/guides/curves.md#periodcurveweights) and further classes. |
| All degrees, a resolving diagram with pure terms and compatible affine covers | [Construction and independence of charts](../papers/sharp-periods/formal/guides/deligne.md#perioddelignecanonical), [strict naturality and independence under comparison of resolutions](../papers/sharp-periods/formal/guides/deligne.md#perioddelignenatural). |

On curves, [finite normalization and completion](../papers/sharp-periods/formal/guides/deligne.md#perioddelignecurvesheets)
and [excision](../papers/sharp-periods/formal/guides/deligne.md#perioddeligneexcision)
reduce the calculations to smooth open curves with finitely many extra
marks. The [pure theory](../papers/sharp-periods/formal/guides/curves.md#periodpureall)
and [logarithmic integrals](../papers/sharp-periods/formal/guides/deligne.md#perioddelignecurveperiods)
determine the flags independently of these choices. In degree one
$W_0$ is the kernel of absolute restriction to the active smooth
components, $W_1$ tests extension from their compactifications,
and $W_2$ is the whole space. [The formula for $F^1$](../papers/sharp-periods/formal/guides/deligne.md#perioddelignecurveperiods)
uses relative periods of logarithmic forms. Outside degree one the
cohomology is pure Tate or zero.

#### Testing higher-dimensional pairs on curves

In relative degree one, pull back classes along **all** regular
maps from marked curves to the given pair. Take the intersections
of the inverse images of the known $W_k$ and $F^p$ on the curves.
These flags are functorial, $W$ is rational, and one reduced closed
subscheme of dimension at most one computes every step of both flags.
Its marking is the inverse image of $Y$. Restriction to it is injective.
[The detection proof](../papers/sharp-periods/formal/guides/curves.md#periodcurvedetection)
uses tame representatives of relative cycles in affine charts and
[a transcendence degree bound](../papers/sharp-periods/formal/guides/curves.md#periodcurvealgebraicity)
for the algebraic supports of semialgebraic paths.

For $h=\dim_{\mathbb C}H^1(X,Y;\mathbb C)$, set

$$
D=2h-\dim W_0-\dim W_1-2\dim F^1.
$$

[Lean proves $D\ge 0$](../papers/sharp-periods/formal/PeriodCurvePullbacks/Rank.lean).
**Equality holds exactly when** there is a mixed Hodge structure
compatible with the curve theory. It is then unique, effective and
graded-polarizable, with exactly the displayed construction of its
flags. Every functorial theory extending the curve structures agrees
on its domain. The inequality and uniqueness hold for every pair.
Proving $D=0$ in general is still open in Lean.

[For nonnegative indices](../papers/sharp-periods/formal/guides/curves.md#periodcurveweights)
the relative weight steps are inverse images of the absolute steps.
Generation by known structures modulo $W_0$ suffices for equality.
This includes vanishing absolute $H^1$ and finite products of
curves with path-connected complex loci and arbitrary product
markings $Y_1\times\cdots\times Y_n$. The markings need not be
connected.

The [degree-one family theorem](../papers/sharp-periods/formal/guides/curves.md#periodcurvevariation)
uses regular pullbacks that jointly generate the stalk at one point
of each path component of a smooth base. If the pairs supplying
the classes have admissible intrinsic variations, this proves
both the rank equality and admissibility for the new variation.
For [two factors](../papers/sharp-periods/formal/guides/curves.md#periodcurveproducts)
with path-connected complex loci, generation follows from a
product description at the test point when both markings are empty,
or both are nonempty and at least one is path connected.

### Boundary admissibility

A graded-polarized system on a stable smooth stratum is
[**accepted**](../papers/sharp-periods/formal/PeriodMixedFlags/Indexed.lean#L34)
when its rational weight steps are increasing and parallel and
its Hodge filtration is algebraic and satisfies Griffiths
transversality in the regular realization. The following are further conditions on a meromorphic
punctured disc. Here C1 and C2 refer to
[Saito, (3.1.5)–(3.1.6)](https://arxiv.org/pdf/1605.00435#page=13).
The same labels have a different meaning in his
[definition of mixed Hodge modules](https://arxiv.org/pdf/1307.2140#page=1).

1. **C1.** After a finite cover making the monodromy unipotent,
   the extended flag steps on the Deligne lattice give locally free
   double grades $\operatorname{Gr}^p_F\operatorname{Gr}^W_k$.
   [The rank test](../papers/sharp-periods/formal/guides/boundary.md#periodboundaryextension)
   rules out jumps in the ranks of the intersections. Extending
   the individual steps alone does not suffice.
2. **C2.** The nilpotent logarithm of the unipotent part of the local
   monodromy admits a filtration $M$ relative to $W$.
   For positive transport $T$ on relative cohomology and $e>0$
   such that $T^e$ is unipotent, set $N=\frac1e\log(T^e)$.
   [Betti transport](../papers/sharp-periods/formal/guides/boundary.md#periodboundarytransport)
   identifies the action of $N$ in the untwisted row frame with
   $-2\pi i B/e$, where $B$ is the nilpotent residue on the cover.
   The [rational test](../papers/sharp-periods/formal/guides/hodge.md#periodadmissiblebetti)
   can use $T^e-1$ on the original stalk. When $M$ exists, the
   unique rational filtration complexifies to $M$ step by step.

<details>
<summary>Why both tests are necessary, and why neither determines the geometric flags</summary>

These written examples modify the supplied flags on variants of
[the Kummer family](https://epiga.episciences.org/15277/pdf#page=8).
Set $F^0=V_{\mathbb C}$ and $F^2=0$.

1. Keep $(\mathbb G_m,\{1,2\})$ fixed over a punctured disc with parameter
   $t$. In relative $H^1$ use $e_0,e_2$ dual to the interval and a positive
   circle. Keep $W_0=W_1=\mathbb Qe_0$ and $W_2=V$.
   The geometric $F^1$ is spanned by $(\log 2)e_0+2\pi i e_2$.
   The different constant line $\mathbb C e_2$ passes both tests with
   the same polarized grades. If instead $F^1=\mathbb C(e_2+t^{-1}e_0)$,
   C2 still holds with $M=W$ since monodromy is trivial. The extended
   line has generator $te_2+e_0$, whose projection to the top weight
   has a simple zero. This gives torsion in the double grade, violating C1.
2. Move the second mark to $t\ne0,1$ and add a disjoint unmarked
   $\mathbb G_m$. Use $e_0,e_1,e_2$ dual to the interval and the two
   circles at $t=2$. A loop around zero adds the first circle to
   the interval. Thus $Ne_1=-e_0$ and $N$ kills both other vectors.
   Use a logarithmic frame $b_j$ agreeing with $e_j$ at 2, with
   $\nabla b_1=b_0\,dt/(2\pi it)$ and $b_0,b_2$ horizontal.
   Prescribe $W_0=\mathbb Q e_0$, $W_1=V$ and
   $F^1=\mathbb C(b_1+i b_2)$. The constant weight-one grade is
   polarized by the alternating form pairing the images of $e_1,e_2$
   to 1. On every meromorphic disc the frame has nilpotent residue
   and constant flags, giving C1. Both weight grades have zero
   monodromy logarithm, forcing $M=W$ if C2 holds. Then
   $NM_1\subset M_{-1}=0$ is impossible. The geometric quotient by
   $W_0$ has weight two, for which $NW_2\subset W_0$ is allowed.

</details>

[Both conditions](../papers/sharp-periods/formal/guides/boundary.md#periodboundarymixed)
on all discs can be tested on [algebraic arcs](../papers/sharp-periods/formal/guides/boundary.md#periodboundarydense)
lying in any given Zariski dense open near the puncture. The arc
need not extend into the stratum at the puncture.
With logarithmic charts and extended flags there is also a
[normal-crossings criterion](../papers/sharp-periods/formal/guides/boundary.md#periodboundaryoverlap).

* In [the limit theorem](../papers/sharp-periods/formal/guides/hodge.md#periodschmiddisc)
  fix the unipotent cover and the identification with the rational
  nearby Betti space. C1 and C2 on the disc are equivalent to the
  existence of a mixed Hodge structure there with the prescribed
  gluing properties. These determine it uniquely. Its Hodge flag
  is the limit on the Deligne lattice, its weight flag is $M$, and
  each step of the original $W$ is a substructure.
  The proof establishes opposition on the pure grades by
  [the one-variable estimates of Sabbah and Schnell](https://www.math.stonybrook.edu/~cschnell/pdf/papers/VHS-disk.pdf)
  and passes to the mixed case by
  [Kashiwara’s three-filtration argument](https://content.ems.press/assets/public/full-texts/serials/prims/22/5/3317/online/10.2977-prims-1195177264.pdf#page=9).
* [The extension theorem](../papers/sharp-periods/formal/guides/hodge.md#periodsaitocurve)
  computes the canonical weights of the localized and intermediate
  differential modules on the **original** disc. For each module
  the intrinsic conditions, including compatibility with the Hodge
  and $V$-filtrations, have a unique solution exactly when both
  tests hold. [Rational nearby and vanishing data](../papers/sharp-periods/formal/guides/hodge.md#periodsaitoinvariant)
  account for the exceptional index at eigenvalue one.
* When both tests hold, [primitive quotients](../papers/sharp-periods/formal/guides/hodge.md#periodprimitivestructure)
  carry polarized Hodge structures. If the Hodge indices lie in
  $[a,b]$ then the limit has weights in $[2a,2b]$ and
  $(T^e-1)^{b-a+1}=0$ whenever $T^e$ is unipotent.

#### When both tests are proved

For an accepted system on any pair, both tests hold if each
stalk has a single weight. More generally, [pointwise rational
splitting](../papers/sharp-periods/formal/guides/hodge.md#periodsaitosplit)
suffices. Each weight step must admit a rational retraction
preserving the Hodge filtration. The chosen retractions need
not vary continuously.

The following geometric theorems construct the filtrations and
verify the tests on the indicated strata. They require no input of
a limiting mixed Hodge structure.

| Families | Hypotheses and reach |
| --- | --- |
| [Isotrivial curves](../papers/sharp-periods/formal/guides/deligne.md#perioddelignegeometriccurves) | Separated ambient families with fibers of dimension at most one. The families become products after algebraic base changes jointly surjective on scheme points. Any moving closed marking. One finite smooth stratification works in all degrees, with the intrinsic flags on the original fibers. |
| [Singular quotients](../papers/sharp-periods/formal/guides/deligne.md#perioddelignevariablesources) | Separated families with fibers of dimension at most one, and finitely many proper maps from isotrivial families. Each point outside the marking and a closed exceptional set has a unique preimage in the disjoint union of the sources. The exceptional set adds finitely many points per fiber. |
| [Affine families of rational curves](../papers/sharp-periods/formal/guides/boundary.md#periodboundarycurvelimits) | Fiber dimension at most one. Reduced components meeting the unmarked locus are rational curves or points. All degrees, with Hodge–Tate limits, $M=W$ and $N^2=0$. The geometric generic version works on a dense principal open. |
| [Moving punctures](../papers/sharp-periods/formal/guides/curves.md#periodpurelocalcurves) | Over a finite-type affine base, complements in smooth, locally isotrivial families of integral projective curves. Stratification allows collisions and whole removed fibers. Each open fiber may have empty, singleton or whole marking. For [two disjoint ordered moving lists](../papers/sharp-periods/formal/guides/curves.md#periodpurepairs) in a fixed smooth integral projective curve, at most one puncture or at most one relative mark suffices in degree one. |
| [Varying proper curves](../papers/sharp-periods/formal/guides/deligne.md#perioddelignesmoothcurvevariations) | After finite smooth stratification of a finite-type affine base, separated smooth families of relative dimension one with proper integral fibers and arbitrary closed markings have graded-polarizable variations in all degrees and admissibility outside degree one. [Further fiberwise criteria](../papers/sharp-periods/formal/guides/curves.md#periodsymmetricfamilies) for finite markings include at most one marked point, vanishing absolute $H^1$ or a suitable symmetry. |
| [Punctured affine lines](../papers/sharp-periods/formal/guides/curves.md#periodmarkedadmissibility) | Relative $H^1$ over a smooth affine base, with disjoint algebraic sections for poles and at least one labeled mark. [The limit](../papers/sharp-periods/formal/guides/curves.md#periodmarkedlimit) is explicit even when sections collide at the boundary. |

For a general stable pair, [joint presentations](../papers/sharp-periods/formal/guides/hodge.md#periodsaitodiagrams)
construct a unique compatible mixed structure on each Betti stalk.
One family of flat rational maps must jointly span the stalk and
another must have zero joint kernel. Every composite between the
known objects must preserve the mixed structures. Graded-polarizable
variations on either side give a variation with the constructed
flags, and admissibility on that side transfers to it.

For an **already accepted** system, the
[admissibility transfer theorem](../papers/sharp-periods/formal/guides/hodge.md#periodsaitojoint)
uses a fixed finite family of accepted admissible systems over
the same base. Rational maps of mixed structures to or from them
must separate or generate the stalks on a dense open. These maps
may vary with the point.

#### What remains open

[Section 3.4 of the manuscript](../papers/sharp-periods/paper.tex)
uses Saito’s direct-image theorem to obtain a smooth mixed Hodge
module on each stratum. A full comparison would produce the
filtered mixed direct image of **every** algebraic pair, identify
its underlying rational complex with the [relative direct
image](#geometric-periods) $K$, and prove admissibility on its
smooth strata. The supplement does not yet construct Saito’s general
category or its direct-image functors. It does not supply a
resolving diagram of pure schemes, prove the rank equality in
degree one, or supply admissible presentations for every pair.
Even on curves, the supplement lacks a general degree-one
admissibility theorem for varying marked families. A limit on nearby cohomology is
not identified here with the cohomology of an arbitrary singular
boundary fiber. See [Saito’s definition of mixed Hodge modules](https://arxiv.org/pdf/1307.2140#page=2).

## Earlier results used by the proof

The theorem names below are relative to `SharpPeriods`.

| Check | Lean statement |
| --- | --- |
| Stated quantitative bounds for smooth absolute, relative and supplied diagram periods | [`Realized.verified`](../papers/sharp-periods/formal/PeriodRealized.lean) |
| Sharpness on scheme pairs and arbitrary local algebraic sections | [`LocalPeriods.LocalClass.verified`](../papers/sharp-periods/formal/PeriodLocalPeriods/Intrinsic.lean) and [`LocalPeriods.LocalClass.module_verified`](../papers/sharp-periods/formal/PeriodRestriction/Modules.lean) |
| Period functions from initial cycles and scalar continuation | [`Variation.Covariant.verified`](../papers/sharp-periods/formal/PeriodCovariant.lean) |
| Flat rational equations on singular projective arrangements | [`GenericCover.verified`](../papers/sharp-periods/formal/PeriodGenericCover.lean) |
| Reduction to generic presentations on every irreducible closed subset | [`Strata.verified`](../papers/sharp-periods/formal/PeriodStrata.lean) |

The [proof guide](../papers/sharp-periods/formal/README.md)
also covers the polydisc and Legendre languages and the lower
bound on cylindrical partitions.

## Intrinsic scheme periods

Fix a separated finite-type family over a complex base locally
of finite type, a closed marking and a degree. Use the
[intrinsic relative de Rham classes](../papers/sharp-periods/formal/guides/periods.md#periodschemeperiods)
obtained from completed affine intersection diagrams. The families
may be singular and nonreduced. The base may be nonaffine.

[`LocalPeriods.LocalClass.any_section`](../papers/sharp-periods/formal/guides/periods.md#periodlocalperiods)
allows any section of these classes on a Zariski open. The map
from the real parameter domain to complex base points is continuous.
On a finite affine cover of its image, incidence and branch labels
must be given by semialgebraic tests. The section need not be given
on those charts. The branch is a single-valued scalar continued
from Betti classes along the allowed paths. Two endpoint classes
agree over a path if their images in the relative homology of the
family pulled back over the path are equal. Under local product
trivializations, this agrees with parallel transport. The classes
may have monodromy.

* [Restriction and gluing](../papers/sharp-periods/formal/guides/comparison.md#periodrestriction)
  give a sheaf of modules over the structure sheaf. Its underlying
  sheaf of sets has the universal property of sheafification on
  the affine basis.
  Evaluation at a complex point specializes regular scalars
  and gives a linear functional on ordinary relative homology.
  The local-chart and sheaf languages agree with exactly the
  same format and degree labels.
* The resulting language defines the same sets with real
  parameters as the [explicit projective periods](#realized-periods)
  and the semialgebraic parameter integrals. For the converse,
  [`AlgSphere.realization_verified`](../papers/sharp-periods/formal/guides/periods.md#periodaffinesphere)
  realizes the affine sphere generators as periods of actual
  scheme fibers.
* For a fixed section, parameter map and cuts, `any_bound` gives
  graph bounds uniform in **all** admissible scalar continuations.
  It bounds the number of connected components of the polynomial
  zero locus in parameter space. On adapted charts the
  sharp degree uses the sum of test budgets. A change from
  unrelated charts supplies finite budgets, with no estimate of
  their size in terms of the initial tests.
* `LocalClass.arbitrary_classes` constructs the branches on a
  finite sign subdivision with at most one independently chosen
  initial class per piece.
  The subdivision gives unique path-independent Betti transport
  in all degrees on each piece. Continuation across pieces is
  a separate condition.

### Comparison along paths

The [intrinsic flat connection](../papers/sharp-periods/formal/guides/comparison.md#periodformalconnection)
is natural under arbitrary changes of affine cover.
[Absolute differential forms](../papers/sharp-periods/formal/guides/comparison.md#periodconnecting)
compute it by the connecting map. Use a finite-type affine complex
base, smooth at the points under consideration. Suppose the selected
class belongs to a finitely generated submodule stable under the
actions of the derivations of the base ring. With local topological
products of pairs,
[`Variation.Covariant.verified`](../papers/sharp-periods/formal/guides/periods.md#periodcovariant)
identifies horizontal dual continuation with Betti transport
for every initial cycle. It needs no basis of the module.

In each labeled path component, it suffices for the scalar germ
to return to itself around every based loop.
`Subsystem.price_from_loops` constructs the value function and
bounds the format and degree of its graph in $\Psi$. Applying
`AlgSphere.Bounds` in `LocalPeriods.FullConclusion` to
`Subsystem.parameterized` gives the sharp cost and the zero bound.
`Subsystem.finite_germ`
tests equality of these germs by a fixed finite list of
derivatives. The result gives no bound on the length of that list.
Injectivity and surjectivity of comparison each propagate
along the paths. Admitting arbitrary initial dual functionals
uses surjectivity at one point per component.

## Realized periods

[`Realized.verified`](../papers/sharp-periods/formal/PeriodRealized.lean)
gives one effective sharp filtration with effective sharp cell
decomposition on the expansion by explicit projective periods,
direct periods given in local coordinates and the periods of
supplied finite diagrams. Both real coordinates of complex
periods are allowed. The result also holds with just the explicit
[projective](../papers/sharp-periods/formal/PeriodCyclic.lean) or
[affine](../papers/sharp-periods/formal/PeriodSphere.lean) families
as generators. All three expansions define exactly the same sets as
the parameter integral language, with real parameters.

Let $N$ bound the size of the fiber and form presentation,
including any cover, diagram and cocycle. The coefficient map
supplies $a$ real slots as functions of $b$ real parameters.
Its graph, including branch cuts, has quantifier-free sign budget
$D$. Write $\Psi$ for the analytic filtration and $\Omega$ for
the sharp one. The two formats and degrees satisfy

$$
F_\Psi,F_\Omega\le A,\qquad
D_\Psi\le(A+3)(D+A+2)^{1000^{b+a+2}},\qquad
D_\Omega\le D .
$$
These estimates apply to [real-valued semialgebraic integrands](../papers/sharp-periods/formal/PeriodTemplates/Tree.lean)
on their absolute convergence loci as well as to the three period
presentations. For the [tree and chart descriptions](../papers/sharp-periods/paper.pdf#page=2)
use $A=U_{630}(N)$, where
$U_j(N)=L_0^{\circ j}(2^{20}+N)$ and $L_0(t)=2^{(t+1)^4}$.
`Counts.upper 630` gives this function. In the Lean declarations
`periodFormat` denotes the larger function $N\mapsto U_{2^{20}+N}(N)$.
The proof combines the [moment equations](#flat-equations-for-weighted-volumes),
the [arithmetic argument](#scaling-exchange-and-arithmetic-nilpotence)
and the [log-Noetherian theorem](SharpLN.md).
[Section 4.9](../papers/sharp-periods/paper.pdf#page=32) explains how
the paper and Lean retain the same graph estimates with different
degree scales. They need not give the same filtration or exponent.
The [calculator](../papers/sharp-periods/README.md#calculate-a-bound)
prints the 630-iteration formula by default. The optimal bound is unknown.

For a polynomial of degree at most $d$ the number of components of
its zero set along a branch on the real line is at most $(D+d+2)^{G(A)}$,
with the same primitive recursive $G$ across all the presentations.
The estimates do not depend on the initial cycle class. Quantified
cuts have a separate bound using the number of auxiliary variables.

There are two independent constructions for the converse inclusion.

* [`Cyclic.complex_verified`](../papers/sharp-periods/formal/PeriodCyclic/Theorem.lean)
  uses smooth projective hypersurfaces. The certificate checks the
  polynomial equation, properness, the fiber Jacobians, the regular
  form in projective charts, the cycle, its transport and its value
  in the integration pairing.
* [`Sphere.verified`](../papers/sharp-periods/formal/PeriodSphere/Results.lean)
  uses covers of affine quadrics. Lean proves smoothness over the
  slot ring and finiteness and étaleness over the open quadric.
  It constructs integer cycles using the signed orthants and proves
  holomorphicity and transport on the stated complex domains.

[Regularized moments](../papers/sharp-periods/formal/PeriodConverse/Language.lean)
recover semialgebraic volumes and absolute integrals, including
their convergence loci, by definable limits. In the other direction,
triangulation expresses the periods as finite linear combinations of
integrals on the path components of sign cells.

## Triangular systems over periods

[`GeometricExtension.verified`](../papers/sharp-periods/formal/PeriodGeometricExtension.lean)
applies the [relative Pfaffian theorem](SharpPfaffian.md#other-closed-results)
to every base filtration satisfying
[`Common.Sharp Rper B G`](../papers/sharp-periods/formal/PeriodCommon/Restricted.lean),
including the one from Theorem 1.1. This hypothesis includes effective
decomposition and retention of the rescaled analytic costs.
[`PfaffianExtension.verified`](../papers/sharp-periods/formal/PeriodPfaffian.lean)
gives the intrinsic version. Adjoin the joint
graphs of all finite $C^1$ chains on open domains. The domains and
partial derivative rules must be definable in the base structure.
Each rule may use the input coordinates and the prefix of the
chain up to and including the state being differentiated. It need
only be defined at the attained arguments.

* The expansion has effective sharp cylindrical cell decomposition.
  It retains every format and degree assigned by the **sharp base
  filtration**, including the period graph bounds.
* A joint graph with $p$ inputs and $n$ states costs $(F,D)$
  if $p+n\le F$, $D>0$, and the domain and each rule graph have
  cost at most $(F,D)$ in the base filtration. A test at the same
  cost may also use $r$ free variables if $p+r\le F$ and its base
  predicate has cost at most $(F,D)$.
* `minimal` shows that adjoining the joint graphs alone suffices.
  Using intrinsic periods, explicit projective periods, explicit
  affine periods or semialgebraic integrals as the base gives the
  same definable sets with real parameters after this extension.
  The [stratified language](#generic-presentations) also has a sharp extension.

The base periods keep their zero bound with exponent $G$. For new
chains the extension supplies its own primitive recursive exponents
for components and cells. This concerns one extension of a fixed
base.

For example, take a real period $q$ on an open interval $V$.
Every $C^1$ solution of $y'=q$ there has graph cost $(F,D)$ in
the extension if $V$ and the graph of $q$ have that cost in the
base, $F\ge 2$ and $D>0$. The bound is independent of the
integration constant. There is no claim that $y$ itself is a period.

<details>
<summary>Lean example for an antiderivative</summary>

After the [supplementary build](#verification), save this example
as `.lake/PrimitiveExample.lean` and run
`lake -f .lake/sharp-periods.toml env lean .lake/PrimitiveExample.lean`.
Here `B` is the sharp base filtration and `A` is the one
supplied by `PfaffianExtension.verified.scheme`.

~~~lean
import PeriodPfaffian

open SharpLN SharpLN.LN SharpLN.Filtration SharpLN.Extension
open SharpPeriods.PfaffianExtension

theorem primitive_example {L B A : Assignment} {E U : ℕ → ℕ}
    (h : ExtensionBounds L B A E U)
    {V : Set (RealSpace 1)} (hv : IsOpen V) (q y : RealSpace 1 → ℝ)
    (hy : ∀ t ∈ V, ContDiffAt ℝ 1 y t)
    (ode : ∀ t ∈ V, ∀ u, fderiv ℝ y t u = q t * u 0)
    {F D : ℕ} (hF : 2 ≤ F) (hD : 0 < D) (hd : B 1 V F D)
    (hr : B 2 (sectionGraph V q) F D) : A 2 (sectionGraph V y) F D := by
  let g : Chain.Data 1 1 :=
    { domain := V, open_set := hv, f := fun x _ => y x
      solution := fun x hx => contDiffAt_pi.mpr (fun _ => hy x hx)
      rule := fun _ _ => ⟨1, Sum.inl, (fun _ _ e => nomatch e), V, q⟩
      defined := fun _ _ _ hx => hx
      equation := by
        intro i t ht u
        rw [Fin.sum_univ_one]
        exact ode t ht u }
  have joint := h.joint 1 1 g F D ⟨hF, hD, .atom hd, fun _ _ => .atom hr⟩
  have he : g.graph = sectionGraph V y := by
    ext x
    change Fin.init x ∈ V ∧ _ ↔ Fin.init x ∈ V ∧ _
    constructor
    · exact fun hx => ⟨hx.1, congrFun hx.2 0⟩
    · intro hx
      refine ⟨hx.1, funext fun i => ?_⟩
      rw [Fin.eq_zero i]
      exact hx.2
  exact he ▸ joint

#print axioms primitive_example
~~~

</details>

## Examples and reductions

* [`Boxes.zero_periods_verified`](../papers/sharp-periods/formal/PeriodDomains/ZeroTheorem.lean)
  covers closed zero-form pairings with transported point cycles.
  [`Relative.exact_periods_verified`](../papers/sharp-periods/formal/PeriodDomains/Relative.lean)
  covers exact relative one-forms on the specified arc chains, with a
  supplied primitive and a charged boundary graph. Both use
  `periodFormat` and retain the sign degree in a common sharp filtration. The
  cost is independent of the number of terms in the cycle.
* [`Volumes.Line.polynomial_integrals_verified`](../papers/sharp-periods/formal/PeriodVolumes/LineTheorem.lean)
  covers polynomial integrands on the line over quantified semialgebraic
  parameter families. It treats unbounded fibers and returns both the
  absolute convergence locus and the graph on that locus.
* [`Boxes.transported_cost`](../papers/sharp-periods/formal/PeriodDomains/Transport.lean)
  assembles general branch graphs from bounded tables of basis
  evaluations. The common cylindrical partition is constructed for
  arbitrary Boolean formulas and alternating quantifiers.
  [`Volumes.volume_reduction_verified`](../papers/sharp-periods/formal/PeriodVolumes/Rates.lean)
  obtains a primitive recursive estimate for semialgebraic integrals
  given a primitive recursive estimate for one family of weighted volumes.

## Flat equations for weighted volumes

[The reduction](../papers/sharp-periods/formal/guides/periods.md#periodvolumes)
uses polynomials $P_0,\ldots,P_\ell,Q$ of degree at most $d$ in $m$ real
variables. All coefficients vary independently. Require $P_0<0$ on the
sphere of radius two and $Q>\prod_i P_i$ on the closed ball. The value
is the Lebesgue integral of $\sqrt{\prod_i P_i/Q}$ in the ball where
all lower labels are strictly positive. A graph bound is needed only
on the admissible part of one dense set of coefficients. The reduction
recovers values at exceptional parameters, including identically zero
labels, by limits.

For $d>0$,
[`Flat.Volume.flat_volume`](../papers/sharp-periods/formal/PeriodFlat/Volume.lean)
constructs a nonzero real polynomial $H$, real polynomial matrices
$A_j$, a polynomial row $L$ and a vector $v$ obtained by retaining or
zeroing specified inverse square root moments. On the admissible part
of $H\ne 0$ the vector is differentiable and satisfies

$$
H\,\partial_j v=A_jv,\qquad H\,\mathrm{volume}=Lv.
$$

The curvature of $A_j/H$ vanishes identically after clearing
denominators. With $q=\ell+2$, the number of states is at most
$C=(1+k)^m$, where $k=(m+q)d$. The matrix entries and $H$ have
total degree at most

$$
B=4^C\big((2+qC)(1+2k)+1\big)(qC+1).
$$

Each entry of $L$ has degree at most $\ell+1+B$.

1. [`Transport.verified`](../papers/sharp-periods/formal/PeriodTransport.lean)
   proves integrability, differentiation and the vertical divergence
   identity for actual Lebesgue moments when polynomial lifts exist.
   A regularization estimate controls the derivatives at moving zeros.
2. [`Connection.exists_pivot`](../papers/sharp-periods/formal/PeriodConnection/Pivot.lean)
   supplies lifts on a dense open set. At a diagonal specialization,
   independent minors give spanning in bounded degree. Cramer's rule
   then gives polynomial numerators with one common denominator.
3. [`Connection.weighted_system`](../papers/sharp-periods/formal/PeriodConnection/Weighted.lean)
   uses the Euler field and the vertical relations to reduce all
   higher moments. It bounds the number of moments and the degrees in
   the coefficients and the reciprocal of the pivot determinant.
4. [`Flat.rational_reduction`](../papers/sharp-periods/formal/PeriodFlat/Theorem.lean)
   applies to **any** finite real rational linear differential system.
   Commuting mixed derivatives gives polynomial relations on every
   solution. A failure of the proposed recovery map to respect the
   differential equations gives further relations. Each nonzero
   relation eliminates a coordinate and increases the degree bound by
   at most a factor of four. The final equations have zero curvature
   and an exact rational map back to the original system.

## Equations over the integers

The stronger theorem
[`Height.bounded_volume`](../papers/sharp-periods/formal/PeriodHeight/Theorem.lean)
supplies the same certificate, including flatness and the integral
identity, with **integer** coefficients. Put $r$ equal to the number
of monomials of degree at most $k$ in $m$ variables. The common
denominator and equation entries have degree at most $4^r(1+2qr)$.
The output degree is at most $\ell+1+4^r(1+2qr)$.

For $m,d,\ell\le N$ and $d>0$, the number of parameters, the number
of states, the degrees and the absolute values of **all** the
integer coefficients are at most

$$
L_0^{\circ 17}(2^{20}+N)\le U_{630}(N),\qquad L_0(t)=2^{(t+1)^4}.
$$

The input parameter values may be arbitrary reals. Here $N$ bounds
the three sizes of the weighted family. The estimate concerns the
equations in its full coefficient space.

* The [universal matrix](../papers/sharp-periods/formal/PeriodHeight/Columns.lean)
  $M$ acts on individual monomial fields and label rates. Its Gram
  determinant is nonzero at a point of full row rank. The polynomial
  right inverse up to that determinant is $M^t\operatorname{adj}(MM^t)$.
* [A derivative weighted by its numerator](../papers/sharp-periods/formal/PeriodHeight/Numerator.lean)
  and [one monomial shift](../papers/sharp-periods/formal/PeriodHeight/Shift.lean)
  give every derivative directly in the truncation. A factor of two
  clears the halves in the divergence law.
* [`Height.integer_reduction`](../papers/sharp-periods/formal/PeriodHeight/Reduction.lean)
  works for arbitrary systems with integer polynomial data of total
  degree at most $a$ and sum of absolute coefficients at most $b$
  per entry. The reduced system and recovery matrix have coefficient
  sums at most $(16+r+a+b)^{7^r}$, with $r$ the number of states.
  The [majorant](../papers/sharp-periods/formal/PeriodHeight/Majorant.lean)
  also includes the moving row and its product with the recovery matrix.

## Scaling, exchange and arithmetic nilpotence

[GKZ.bounded_volume](../papers/sharp-periods/formal/PeriodGKZ/Theorem.lean)
strengthens the integer result. In the following formulas $u$ is the
moment with numerator $x^\beta$. Write $s_{j,a}$ for the coefficient
of $x^a$ in label $j$, including the roof as a label. On the generic
locus the true moments satisfy

$$
\begin{aligned}
\sum_a s_{j,a}\,\partial_{j,a}u &= -u/2,\\
\sum_{j,a} a_i s_{j,a}\,\partial_{j,a}u &= -(\beta_i+1)u,\\
\partial_{j,a}\partial_{k,b}u &= \partial_{j,c}\partial_{k,e}u
  &&(a+b=c+e).
\end{aligned}
$$

The [exchange proof](../papers/sharp-periods/formal/PeriodGKZ/Exchange.lean)
passes each derivative's monomial factor into the numerator. It
justifies interchange of the derivatives even when the new numerator
exceeds the state cutoff. [Elimination](../papers/sharp-periods/formal/PeriodGKZ/Iteration.lean)
enforces the identities on the system itself as
[polynomial equalities](../papers/sharp-periods/formal/PeriodGKZ/Laws.lean).
Deleted states have Euler weight zero. The improved denominator and
matrix degree bound is $3^r(1+2qr)$. Replace $7^r$ by $6^r$ in the
coefficient estimate for the reduction. The same 17 iterations of
$L_0$ still bound the full integer data.

[Bridge.arithmetic_volume](../papers/sharp-periods/formal/PeriodBridge/Arithmetic.lean)
puts three properties on **one system** for the volume.

* The retained moments extend to complex horizontal germs on the
  admissible part of the principal open. The scalar output is real
  analytic there. [Compact graph estimates](../papers/sharp-periods/formal/PeriodBridge/Compact.lean)
  are uniform in the solution and the output row of bounded degree.
* Its complexification has a [finitely generated differential ring](../papers/sharp-periods/formal/guides/boundary.md#periodnil)
  in which the coordinate $p$-curvatures are nilpotent modulo each
  odd prime $p$. For each coordinate one exponent works for all such
  primes and all rows. The exponent is existential.
* A [projective alteration](../papers/sharp-periods/formal/guides/periods.md#periodalteration)
  covers the principal open, including approaches to infinity.
  Primitive recursive functions bound the number of charts, dimensions,
  orders, polynomial degrees and coefficient norms.

## A full one-variable graph theorem

[Roots.full_verified](../papers/sharp-periods/formal/PeriodRoots/Theorem.lean)
bounds the Ψ graph of the universal weighted integral for **every**
admissible univariate coefficient tuple. For each degree and label
count the proof gives one format and one degree. This result gives
no numerical upper bound on those two integers.

1. [Flat logarithmic systems](../papers/sharp-periods/formal/PeriodDlog/Family.lean)
   with constant Hermitian residues on a full-rank affine hyperplane
   arrangement have uniform graph bounds for horizontal solutions.
   Order the absolute values of homogeneous linear forms and use
   ratios of successive forms in compact charts. The residues along
   the coordinate planes remain Hermitian. Solutions are used only
   on the regular locus.
2. The [moving-root equations](../papers/sharp-periods/formal/PeriodRoots/Flow.lean)
   are of this type. Differentiating the actual integrals and translating
   the integration variable with one root cancels an apparent double
   pole. [Interpolation](../papers/sharp-periods/formal/PeriodRoots/Interpolation.lean)
   recovers the original numerator.
3. [Polynomial charts](../papers/sharp-periods/formal/PeriodRoots/Charts.lean)
   cover all generic real inputs, including pairs of nonreal conjugate
   roots. [Continuity and graph closure](../papers/sharp-periods/formal/PeriodBridge/Closure.lean)
   include degree drops, multiple roots and zero labels. This last
   step works in arbitrary fiber dimension.

## Semialgebraic integrals in arbitrary dimension

[Bridge.integrals_verified](../papers/sharp-periods/formal/PeriodIntegral.lean)
proves that a single monotone function bounds both the format and degree
in $\Psi$ of the absolute-convergence locus and the graph of the integral
there. The argument allows unbounded fibers and alternating quantifiers.
Its inputs are the maximum number of simultaneous real variables and
bounds on the number and degree of the distinct sign tests for the
integrand graph. Coefficients of those tests are arbitrary reals.

[Bridge.volumes_verified](../papers/sharp-periods/formal/PeriodIntegral.lean)
also gives a graph bound on the **whole** admissible coefficient locus
for the universal weighted family in any dimension and any positive
degree cap. Both results are unconditional. This proof chooses a finite
scale for each system and takes maxima over bounded triples of sizes.
It establishes existence and uniformity of the bound.

The [arithmetic proof of regularity](../papers/sharp-periods/formal/guides/boundary.md#periodkatz)
transports nilpotence to the transverse Euler derivation. It rules out
positive pole slopes and proves a Fuchs relation of order at most the
rank with rational indicial roots. The
[specialization and rationality argument](../papers/sharp-periods/formal/guides/periods.md#periodsplit)
uses reduction at large primes. These results imply quasi-unipotence
of the actual local monodromy and yield a logarithmic cover of the
whole principal open. Horizontality of the moments, graph closure and
the volume reduction finish the integral proof.

### The explicit bound

Write $U_j(N)=L_0^{\circ j}(2^{20}+N)$. The previous existence
argument can now be made effective.

1. [Integer polynomial root gaps](../papers/sharp-periods/formal/PeriodGaps.lean)
   bound the projection and lifting charts. A
   [Hermann bound](../papers/sharp-periods/formal/PeriodGauges/WindowBound.lean)
   bounds the rational gauge degrees. The
   [combined count](../papers/sharp-periods/formal/PeriodCounts.lean)
   places the discrete data within $U_{100}(N)$.
2. [The cover condition](../papers/sharp-periods/formal/PeriodWitness/Formula.lean)
   is a real sign formula with one free scale. Its quantified variables
   include the coefficients of the local charts and gauges. The
   [integer cutoff](../papers/sharp-periods/formal/PeriodLogic/Cutoff.lean)
   replaces the compactness witness and gives a scale within $U_{119}(N)$.
3. [`Witness.verified`](../papers/sharp-periods/formal/PeriodWitness/Theorem.lean)
   gives $U_{223}$ for the dense weighted graph, $U_{225}$ on the
   full admissible locus and $U_{252}$ for general integral graphs
   and absolute convergence, with the variable and test caps above.
4. [`Templates.tree_verified`](../papers/sharp-periods/formal/PeriodTemplates/Tree.lean)
   takes a syntax-tree description of the integrand graph and an
   independently charged parameter-and-slot relation. For the integral
   graph and convergence locus this declaration uses `periodFormat`
   and retains degree $D$ in the integral language.
   [`Realized.Results`](../papers/sharp-periods/formal/PeriodRealized/Estimates.lean)
   gives the tree estimate in the scalar period language at $U_{630}(N)$.
   [`Templates.verified`](../papers/sharp-periods/formal/PeriodTemplates/Theorem.lean)
   also gives the smaller $U_{255}$ and allows quantified cuts.
   The sharp filtration supplies effective cell decomposition and
   polynomial bounds for the connected components of zero sets.

## Transported integration pairings

[`Stokes.sharp_verified`](../papers/sharp-periods/formal/PeriodIntegration.lean)
proves the numerical period bounds with either `periodFormat` or $U_{498}(N)$.
Here $N$ bounds the dimension, ambient arity and sign descriptions of
the embedded pair, the validity guard and the coefficient graphs.
Both results allow flat classes and path-independent scalar branches.

* For [`Stokes.Given`](../papers/sharp-periods/formal/PeriodStokes/Periods.lean)
  the input consists of ambient forms locally $C^1$ along the pertinent
  loci. The relative differential identities are tested on analytic
  germs there. [Stokes’ theorem](../papers/sharp-periods/formal/guides/periods.md#periodstokes)
  and comparison of tame and ordinary relative singular homology
  construct the unique integration pairing.
* For [`Triangulating.Embedded`](../papers/sharp-periods/formal/PeriodTriangulation/Input.lean)
  a specified pairing must agree with the integrals on tame chains.
  This version needs continuity along the fibers and does not require
  ambient differentiability of the forms.

[Quantitative Hardt triviality](../papers/sharp-periods/formal/guides/periods.md#periodelementary)
supplies simultaneous triangulations, even for unbounded or empty
fibers. The [cycle comparison](../papers/sharp-periods/formal/guides/periods.md#periodcycles)
uses finite representatives with unrestricted complex coefficients.
The graph degree in $\Psi$ is at most $(A+3)(D+A+2)^{1000^{b+a+r+2}}$,
where $A$ is the chosen format and $r$ counts quantified coordinates.
The degree in the sharp filtration is $D$.

## Chart and diagram inputs

* [`Forms.lists_verified`](../papers/sharp-periods/formal/guides/periods.md#periodforms)
  covers polynomial quotient forms on nonvanishing patches with
  $U_{509}$. Compatibility is intrinsic to the fiber.
* [`Intrinsic.branches_verified`](../papers/sharp-periods/formal/PeriodIntrinsic/Branches.lean)
  covers chart lists with separate descriptions of the coordinate
  maps and form coefficients. It evaluates a closed form, or the
  relative difference with a primitive on the closed subspace.
  [Independence of representatives](../papers/sharp-periods/formal/PeriodIntrinsic/Independence.lean)
  allows an ambient smooth partition of unity without charging its
  complexity. The graph cost is derived from the chart data on tame
  simplices. The smaller bound for this case is $U_{542}$.
* [`Diagram.Charted.verified`](../papers/sharp-periods/formal/PeriodDiagramAtlas.lean)
  handles weighted face maps, the diagram cocycle and a class
  transported in total homology. A [uniform filling theorem](../papers/sharp-periods/formal/PeriodFilling/Results.lean)
  supplies controlled semialgebraic fillings of ordinary boundaries.
  [The diagram proof](../papers/sharp-periods/formal/PeriodDiagram.lean)
  constructs the unique pairing on the total homology of ordinary
  singular chains. For rational weights,
  [`Diagram.homology_verified`](../papers/sharp-periods/formal/PeriodDiagramHomology.lean)
  identifies this calculation with rational semialgebraic diagram
  homology tensored with $\mathbb C$, including the pairing and
  agreement over paths. The smaller format is $U_{630}$ for chart lists.

### Worked example on the marked punctured line

[Section 4.8 of the paper](../papers/sharp-periods/paper.pdf#page=30)
follows the straight path from 1 to $t$ with $1\lt t\lt 2$ in
$`(\mathbb C^\times,\{1,t\})`$. The relative pairing of $dz/z$
with endpoint correction $z$ is $\log t-(t-1)$.

1. For the chart presentation, check [the pair and its marking](../papers/sharp-periods/formal/PeriodIntrinsic/Family.lean),
   [local extensions](../papers/sharp-periods/formal/PeriodIntrinsic/Pullback.lean)
   and [agreement on overlaps](../papers/sharp-periods/formal/PeriodIntrinsic/Atlas.lean).
   The paper uses the two coordinates $z$ and $w=1/z$ with $dz/z=-dw/w$.
   All coordinates and coefficients extend on the open set $|z|^2\gt 0$.
   [Syntax](../papers/sharp-periods/formal/PeriodIntrinsic/Syntax.lean)
   charges their formulas separately, so $N=5$ suffices with a power node for each square. See [the chart estimate](../papers/sharp-periods/formal/PeriodIntrinsic/Branches.lean)
   for the additional transport hypothesis.
2. For an executable proof, take the real integral of $1/x-1$ on
   $1\le x\le t$. In [`MarkedLogExample.lean`](../papers/sharp-periods/examples/MarkedLogExample.lean),
   `evaluate` proves convergence and computes the integral.
   `template_bound` checks three polynomial trees with at most seven
   nodes apiece. `invariant` and `budget` check the domain and the
   equality of the coefficient with the parameter at degree cost seven.
   `identify` removes the coefficient coordinate.
3. [`Templates.TreeEstimates`](../papers/sharp-periods/formal/PeriodTemplates/Tree.lean)
   applies in the filtration of `theorem11`.
   [`marked_log` and `marked_log_zeros`](../papers/sharp-periods/examples/targets.txt)
   give cost $(U_{630}(7),7)$ and a bound $(r+9)^e$ with one exponent
   for all degree-$r$ real polynomial tests. The projected zero set
   includes the whole zero interval when the polynomial is zero.

The identification of the path with a transported relative class,
the two-chart calculation and the area substitution are written arguments.
For that area, the [arithmetic check](../papers/sharp-periods/checks/check_index.py)
recomputes the degree cutoff 128, the 8,385 moments and the lift
matrix dimensions $50{,}310\times 51{,}528$.
For the formal proof see the [moment equations](#flat-equations-for-weighted-volumes),
[scale and integral bounds](../papers/sharp-periods/formal/PeriodWitness/Theorem.lean)
and [cost of the chart presentation](../papers/sharp-periods/formal/PeriodIntrinsic/Theorem.lean).

The two example targets have a separate manifest. To check them and
the written arithmetic from the repository root, run

~~~sh
python scripts/check_extensions.py example-periods --replay
python papers/sharp-periods/checks/check_index.py --all --test-mutations
~~~

## Reading the bounds from equations

[`Slots.verified`](../papers/sharp-periods/formal/guides/periods.md#periodslots)
counts $L\binom{h+d_x}{h}$ real coefficients for $L$ polynomials of
degree at most $d_x$ in $h$ variables and twice as many for complex
coefficients. The real expansion has written size at most
$16(s+b+h+a+d_x+k+2)^4$. For a rational parameter map of degree
at most $d_t$ one can use $D=1+D_U+2a(d_t+2)$. These estimates
also allow piecewise substitution, with the maximum format and the
sum of degrees.

The [regular real zero criterion](../papers/sharp-periods/formal/guides/periods.md#periodcriterion)
is Theorem 8.1. It applies to any collection of analytic lists on
open boxes with rational partial derivatives. A polynomial bound
on regular square systems in independent copies suffices for
sharp cell decomposition in the expansion with exponentiation
and in every reduct. Primitive recursive input bounds give
primitive recursive exponents for the full expression filtration.
The exponential graph costs $(2,1)$.

## Algebraic classes and continuation

* [`DeRham.verified`](../papers/sharp-periods/formal/guides/comparison.md#periodderham)
  identifies the form modules with exterior powers of Kähler
  differentials. The exterior differential, its square and its
  compatibility with pullback are checked on the adic completions.
* [`Hartshorne.verified`](../papers/sharp-periods/formal/guides/periods.md#periodhartshorne)
  constructs the integration pairing for a completed algebraic
  class on a finite diagram. The functional on Betti cycles is
  independent of the finite lifts and of the cocycle in the class.
  The graph bound is $U_{582}$ for the given presentation.
* [`AffineRings.verified`](../papers/sharp-periods/formal/guides/periods.md#periodaffinerings)
  constructs the presentation from finite-type complex algebras,
  ideals and pullbacks in a finite diagram. The loci may be singular.
  The bound depends on the algebraic data and the class, uniformly
  over the domain and the initial homology class.
* [`Continuation.verified`](../papers/sharp-periods/formal/guides/periods.md#periodcontinuation)
  allows the transported vector to change after a loop, provided
  the specified scalar evaluation agrees. For principal equations
  there are logarithmic, transverse and arithmetic criteria.
* [`Bundle.verified`](../papers/sharp-periods/formal/guides/periods.md#periodbundle)
  handles algebraic frames on a locally embedded stratum and
  constructs a finite analytic cover from a logarithmic model on
  a projective compactification. Real residue exponents suffice
  for definability. Rational exponents give quasi-unipotence.

## Relative periods on algebraic schemes

[`Cech.verified`](../papers/sharp-periods/formal/guides/periods.md#periodcech)
identifies the homology of the signed cover diagram with ordinary
relative singular homology and respects transport.
[`Schemes.verified`](../papers/sharp-periods/formal/guides/periods.md#periodschemes)
uses the complex points of Mathlib schemes and their categorical fibers.
In the separated finite-type case the affine intersections and their
restriction maps give the required relative diagram. The same proof
works whenever those intersections are affine. On arbitrary overlaps
a finite list of principal opens gives the changes of coordinates.

For a finite algebraic pair,
[`AlgebraicPairs.Covering.Atlas.comparison`](../papers/sharp-periods/formal/PeriodAlgebraicPairs/GraphBound.lean)
constructs the unique integration map from the specialized completed
de Rham classes to the dual of relative Betti homology. The
[embedding comparison](../papers/sharp-periods/formal/guides/comparison.md#periodhomotopy)
and [formal Poincaré lemma](../papers/sharp-periods/formal/guides/comparison.md#periodformalsmooth)
remove the choice of compatible polynomial or smooth embedding.
[`AffineDescent.singular`](../papers/sharp-periods/formal/guides/comparison.md#periodaffinedescent)
compares subcovers using local principal refinements. Its proof uses
[exactness on completed affine modules](../papers/sharp-periods/formal/guides/comparison.md#periodkoszul)
and [localization of Kähler forms](../papers/sharp-periods/formal/guides/comparison.md#periodlocalization).
The construction of the integration map does not assert that it is an
isomorphism.

## Geometric differential equations

[`General.intermediate`](../papers/sharp-periods/formal/guides/periods.md#periodgeneral)
gives the simultaneous period theorem for languages containing the
explicit projective graphs and generated within the realized language
enlarged by certified horizontal pairings. The algebraic tests for
these additional graphs are qualitative. They require no cost bound
on the generic frame or on a compactification.

* [Relative Cartan calculus](../papers/sharp-periods/formal/guides/periods.md#periodcartan)
  constructs the connection as a connecting map.
  [Spreading the equations](../papers/sharp-periods/formal/guides/periods.md#periodspread)
  supplies a finitely generated coefficient ring. In the
  [projective case](../papers/sharp-periods/formal/guides/periods.md#periodproper),
  the proof derives finite dimension and arithmetic nilpotence for
  the full connecting module and its differential subquotients.
* [Fixed-twist projective cohomology](../papers/sharp-periods/formal/guides/periods.md#periodcoherent)
  is finite over a Noetherian base. The proof uses a finite number
  of successive modules of homogeneous relations. It does not
  assume a finite free resolution.
  [Localized modules](../papers/sharp-periods/formal/guides/periods.md#periodsheaves)
  give the graded presentation.
  [Projective charts](../papers/sharp-periods/formal/guides/periods.md#periodproj)
  use ordinary coordinate ratios, identified with Mathlib's
  homogeneous localizations and their restrictions.
* [The generic point](../papers/sharp-periods/formal/guides/periods.md#periodpoint)
  supplies the finite function field and its commuting derivatives
  from a connected implicit patch. A reduction of relative cocycles
  checks a proposed equation. For a projective subquotient a
  regular equation exists on a nonempty principal open.
* [Restriction of scalars](../papers/sharp-periods/formal/guides/periods.md#perioddescent)
  and [continuation across an exceptional locus](../papers/sharp-periods/formal/guides/periods.md#periodetale)
  allow any semialgebraic cut of the patch when the given equation
  is regular there. The cut can lie entirely inside the exceptional
  locus of the auxiliary generic basis.

### Which intrinsic systems have geometric origin?

[`Mixed.Origin`](../papers/sharp-periods/formal/guides/boundary.md#periodmixed)
is an algebraic criterion on differential modules. Projective
systems and constants generate it under operations including
subquotients, exact sequences, tensor products and duals.
Use a finite extension of $\mathbb C(t_1,\ldots,t_n)$ with
derivations extending the coordinate derivatives. Over this
field the criterion implies finite rank and arithmetic nilpotence
in every frame. The supporting ring can depend on the frame.
[`Nearby.periods`](../papers/sharp-periods/formal/guides/boundary.md#periodnearby)
provides an independent route using rational exponents of
transverse Euler operators.

* [Smooth projective schemes](../papers/sharp-periods/formal/guides/periods.md#periodsmoothprojective)
  and [closed inclusions](../papers/sharp-periods/formal/guides/periods.md#periodclosedprojective)
  yield compatible charts from the schemes and their morphisms.
  [Formal comparison](../papers/sharp-periods/formal/guides/comparison.md#periodformalcomparison)
  identifies the smooth-pair module with the completed system.
  [Logarithmic comparison](../papers/sharp-periods/formal/guides/comparison.md#periodlogcomparison)
  treats the open complement of a supplied normal crossings boundary.
* The [relative long exact sequence](../papers/sharp-periods/formal/guides/comparison.md#periodformalpair)
  and [Mayer–Vietoris sequence](../papers/sharp-periods/formal/guides/comparison.md#periodformalunion)
  are horizontal. [Removing nilpotents](../papers/sharp-periods/formal/guides/comparison.md#periodthickening)
  preserves the completed cohomology, connection and pairing.
* [`GenericCover.verified`](../papers/sharp-periods/formal/guides/periods.md#periodgenericcover)
  treats singular closed pairs in a smooth projective scheme,
  on **any** finite affine cover. In degree $k$, smooth closed
  representatives suffice for intersections of up to $k+1$
  pieces of the first support and $k$ pieces of the marking.
  The marking is unrestricted in degree zero. Separate
  arrangements also work when pairwise intersections are
  finite unions of members of the same arrangement. The test
  requires neither transversality nor intersections between
  the two arrangements. A basis of the full generic module gives
  a flat rational equation without poles on a nonempty principal
  open. If independent classes span a differential submodule
  with a pole-free equation on the original patch, its single-valued
  horizontal pairings are definable there.
* [`FormalMotion`](../papers/sharp-periods/formal/guides/comparison.md#periodformalmotion)
  proves algebraic homotopy invariance, including singular
  homogeneous cones. Its detection criterion allows several
  geometric pullbacks to detect only the subsystem generated
  by the given classes, modulo incoming geometric images.

## Generic presentations

[`Strata.verified`](../papers/sharp-periods/formal/PeriodStrata.lean#L504)
reduces the comparison to a generic presentation on **each
irreducible closed subset**, including the exceptional loci.
More precisely, let $X$ be a graph and $u$ its map to a
finite-type base $S$. For each scheme point $s$, find a
Zariski neighborhood $V$ of $s$ such that

$$
u^{-1}\big(\overline{\{s\}}\cap V\big)
$$

has a [presentation](../papers/sharp-periods/formal/PeriodStrata.lean#L193)
by intrinsic periods, certified horizontal pairings, sign tests
or the allowed unions, differences and images. The
[pointwise condition](../papers/sharp-periods/formal/PeriodStrata.lean#L380)
includes nonclosed points. Noetherian induction partitions $S$
into finitely many disjoint locally closed irreducible pieces with
presentations on their inverse images. A finite affine cover with
semialgebraic incidence also allows induction on the image of a
parameter map over a base locally of finite type.

If each generator admits such a presentation and the language
defines the explicit projective period generators,
[`Strata.projective`](../papers/sharp-periods/formal/PeriodStrata.lean#L347)
gives the simultaneous sharpness conclusions. No bound on the
number of strata is needed.

The [geometric construction](#geometric-periods) now proves
definability on all the required strata and realizes the sphere
generators. [`Realized.intermediate`](../papers/sharp-periods/formal/PeriodRealized.lean)
needs only the corresponding qualitative inclusions for the
simultaneous sharp filtration and quantitative bounds.

## Verification

Run the [supplementary checks](Extensions.md#rebuild-and-replay)
from the repository root.

~~~sh
python scripts/check_extensions.py periods --replay
python scripts/check_extensions.py sharp-periods --replay
lake -f .lake/sharp-periods.toml env lean -DautoImplicit=false -DwarningAsError=true papers/sharp-periods/checks/ScopeCheck.lean
~~~

The last command checks the separate Legendre example and prints
its axioms. To replay the example and the closed main theorem
together, use the review targets.

~~~sh
python scripts/check_extensions.py review-sharp-periods --replay
~~~

See the [claims and checks](Claims.md#algebraic-periods) for the
separate scalar and example targets. The December 20 record below
refers to the full supplement.

For provenance, the repository records the [closed scalar theorem and
geometric comparison at `a62369b`](https://github.com/agerko1729/o-minimality/blob/a62369b82d50d42cbb6e343c4a259f169886f43f/papers/sharp-periods/formal/PeriodTheorem11.lean)
and the [explicit bounds and intrinsic scheme language at `c49f7bb`](https://github.com/agerko1729/o-minimality/blob/c49f7bb62c4cc3e326415cec12039ab5f8fb2c85/docs/SharpPeriods.md).

With compatible `lean4lean` and `nanoda_bin` installed, use
`--three-kernels` in place of `--replay` to run all three checks.

[Combined entry](../papers/sharp-periods/formal/PeriodResults.lean) ·
[Targets](../papers/sharp-periods/formal/targets.txt) ·
[Export checksum](periods-export.sha256)

### Results on 20 December 2026

The [Windows checks](Extensions.md#local-verification-on-windows)
used Lean 4.35.0. The combined entry imports **5,597** supplement
modules and **679** other modules of the root project. For this
update, Lean recompiled all **1,962 new or changed modules**
with `autoImplicit=false` and `warningAsError=true`. The source
and compiled files of the 3,635 unchanged supplement modules and
679 shared modules were checked against the earlier rebuild.
All [four examples](../papers/sharp-periods/formal/guides/hodge.md#periodsaitoresults-extracting-the-curve-theorems-in-lean)
extracting the curve theorems and the two comparison criteria
compiled with the same strict settings. So did both
[scalar examples](../papers/sharp-periods/formal/README.md#what-to-check-first)
extracting consequences of Theorem 1.1.

| Check | Result |
| --- | --- |
| [Dependency audit](../scripts/AuditAdditions.lean) | 111,760 supplement declarations, 250,902 including dependencies. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. |
| [Manifest](../papers/sharp-periods/formal/targets.txt) | 847 theorem bodies, including 145 checked against named closed propositions. |
| [Geometric](../papers/sharp-periods/formal/guides/periods.md#periodgeometricresults) and [mixed](../papers/sharp-periods/formal/guides/hodge.md#periodsaitoresults) groups | Expanding the groups gives 1,542 named theorems, including 840 with checked closed types. All 507 new group theorems and the combined mixed statement were checked individually in Lean and in the export. |
| Proof export | A direct export and a separate Lake environment of recompiled modules gave byte-identical streams. Lean's default kernel, `lean4lean` and Nanoda accepted the full 2,941,012,348-byte export. |
| Compiled environment | `leanchecker --fresh PeriodResults` replayed the complete import graph in an initially empty kernel. |

In the first replay, evaluating a few implicit identifications
was prohibitively slow. In [the line comparison](../papers/sharp-periods/formal/PeriodDeligneLineBetti.lean),
[the transport of the lattice](../papers/sharp-periods/formal/PeriodPureTransfer/Polarization.lean)
and [the inverse maps of closed immersions](../papers/sharp-periods/formal/PeriodPureEmbedded/Kernel.lean),
the proofs now use explicit intermediate equalities or maps.
Lean recompiled these files and 787 dependent modules. The
two independent compilations agreed on all 1,962 new or changed
modules. The [checksum](periods-export.sha256) and the kernel
verdicts above use the final proofs.

`#print axioms` reported exactly the three permitted axioms
for `SharpPeriods.theorem11` and `SharpPeriods.SaitoResults.verified`.
Both the Lean audit and the export check rejected
`SharpPeriods.SaitoCurve.Claims` as the type of
`SharpPeriods.SaitoResults.verified`. Its type is
`SharpPeriods.SaitoResults.Claims`. The three kernels also
accepted the separate [12 period theorems](period-targets.txt)
with the [original checksum](extension-exports.sha256).

### Checking the individual statements

After running the supplementary checks, run this Python code from
the repository root to check the individual theorem names and
closed types in the same export. It gets the additional names
from the references in the two groups of Lean files.

~~~python
from pathlib import Path
import re
from scripts import check_extensions as checks

root = Path("papers/sharp-periods/formal")
targets = checks.read_targets(root / "targets.txt")
for folder in ("PeriodGeometricResults", "PeriodSaitoResults"):
    for path in sorted((root / folder).glob("*.lean")):
        text = path.read_text("utf-8")
        for name in re.findall(r"([\w.]+)\.verified\b", text):
            prefix = "SharpPeriods." + name
            theorem = prefix + ".verified"
            expected = prefix + ".Claims"
            assert targets.get(theorem) in (None, expected)
            targets[theorem] = expected

checks.check_export(Path(".lake/sharp-periods.ndjson"), targets)
print(len(targets), "theorems checked")
~~~

Kernel replay checks the proofs of the formal statements.
Whether their definitions and hypotheses match the manuscript also
requires mathematical review.
