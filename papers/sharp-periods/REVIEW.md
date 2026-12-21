# Adversarial review of the period paper

[Revised paper](paper.pdf) · [Source](paper.tex) · [Verification of this revision](../../docs/AdversarialReview.md)

**21 December 2026 · Internal AI review of [the manuscript and Lean supplement at revision 222ed5b](https://github.com/agerko1729/o-minimality/tree/222ed5bd4a13b45f0dd0a6e81e2a80a47bfc39b8/papers/sharp-periods).** The earlier readings are preserved [below](#historical-reviews).

**Recommendation on the submitted version — major revision.** The paper and Lean used different conditions on scalar continuation. The proof worked on strata with local products while leaving the conditions on a given Gauss–Manin stratum unclear. The original argument using local products preserves the lattices of the individual fibers. Rational comparison alone cannot ensure this, although [rational stability in all degrees suffices for qualitative definability](#what-if-only-the-rational-fiber-cohomology-is-stable). The first six tests below identify the scope of the claims and the reasons for the hypotheses. I found no counterexample to the revised statement. External mathematical review is still needed, especially for the explicit size calculation. Checking a different proof of the bound in Lean does not validate that calculation.

[Counterexamples and corrections](#counterexamples-and-corrections) · [Reading the Lean claims](#reading-the-lean-claims) · [Earlier work](#earlier-work) · [Degree cutoff and rank](#degree-cutoff-and-rank) · [Independent surface calculation](#independent-surface-calculation) · [Remaining risks](#remaining-risks)

## Counterexamples and corrections

1. **A flat rational system does not guarantee flatness of the fiberwise integral lattice (§3.4).** The Borel argument works with that lattice when it is flat. For $p(u,v)=u^m v$ on $\mathbb A^1\times\mathbb G_m$, $m\ge2$, the preimage of a disc around zero retracts to the central fiber by shrinking $u$. A noncentral fiber, parametrized by $u$, has $v=t/u^m$. Its first homology maps to the tube by multiplication by $-m$. Rational comparison succeeds and the integral image has index $m$. The revision states the [integral stability condition](formal/PeriodRelativeBettiLocal/Stable.lean), gives a finite stratification by local products, and explains the weaker hypotheses under which the same graphs remain definable. No cost is assigned to finding that stratification.
2. **Smoothness does not give base change for a nonproper family (§3.4).** Remove the origin from $\mathbb A^2$ and project to the second coordinate. The first cohomology of the central fiber has rank one. The first cohomology of a sufficiently small tube vanishes, since the tube retracts onto a $3$-sphere. The revised argument forms the relative direct image *after* restricting the pair. It states the shift explicitly. A degree-$k$ local system on a smooth stratum of complex dimension $d$ gives the perverse layer in degree $k+d$.
3. **An analytic comparison alone is insufficient (Proposition 3.1).** On the affine line $y'=iy$ has trivial Betti monodromy but is irregular at infinity. The imaginary part of the solution $e^{it}$ has infinitely many isolated zeros on the real line. Regular singularity alone also fails, as $ty'=iy$ on the punctured line shows. The paper now explains the two obstructions separately.
4. **Agreement of values and agreement of germs differ (§§1, 3.4).** On $y^2=t$, pair the zero-form $sy$ with one point and restrict to $s=0$. A loop changes the sign of the ambient germ. Every observed value is zero. [The Lean branch condition](formal/PeriodGeometricPeriods/Branches.lean) tests the observed values. The paper and [Lean documentation](formal/PeriodGeometricScalar/README.md) now use this condition. The argument explains why flat classes on contractible cells give the same definable sets. The full relation of continuations of the logarithm still has an infinite discrete fiber and is excluded.
5. **Uniformity in the initial class has limits (§1.1).** On a fixed point fiber switch between the point and the zero class on successive intervals. Ignoring the cuts would give a fixed budget and unboundedly many zero components. Taking a polynomial zero-form of unbounded degree on the same family defeats a cost bound using Betti numbers only. The revision states what the size $N$ and sign budget $D$ must include. The bound counts connected components, so a whole interval of zeros counts once.
6. **The volume limit needs its exceptional cases (§4.2).** At a coefficient tuple with an identically zero test the closure of the weighted-period graph can be multivalued. For $P_0=1-x^2$, $P_1=\pm\epsilon(1+x^2)$ and $Q=\epsilon(2+x^8)$, both paths end at the same tuple. One integral is zero and the other stays strictly positive. The paper already removed identically zero tests. It now shows why this step must precede closure.
7. **The elliptic estimate was unnecessarily weak (Proposition 2.3).** The revised proof uses a zero-free solution, a constant weighted Wronskian and five Euler equations. It checks the rule norms, the extension radius, variable order and each of the two chart degrees. This gives $(11,4d+8)$ in place of $(259,4d+30)$. On $0<p(t)<1$ the absolute integrand is bounded almost everywhere by $4|q(t)|(1-p(t))^{-1/2}(1-u^2)^{-1/2}$. This gives membership in the reduct by Proposition 4.1 without a uniform integrable bound up to $p=1$. The [calculator](checks/period_bounds.py) uses the stronger estimate. An [exact series test](checks/check_new.py) starts with the binomial coefficients of the normalized integral and recovers the five equations through degree 32 for two constants of integration. Changing the final $-B$ to $+B$ fails the test.

### What if only the rational fiber cohomology is stable?

Item 1 rules out identifying the individual integral lattices by rational comparison. It does **not** rule out a regular connection with quasi-unipotent boundary monodromy. Use the basis and path tests in every degree over $\mathbb Q$, or assume that all $\mathcal H^k(K_S)$ are local systems whose natural stalk restriction maps to rational fiber cohomology are isomorphisms matching the prescribed transport. **A rank test is insufficient.** In the degree-zero example in §3.4 the source and target each have rank two at every point. At zero one summand of the domain loses its entire fiber and the other has two components. The actual map $(a,b)\mapsto (b,b)$ has rank one.

The all-degree hypothesis matters for the calculation of perverse cohomology by a single shift. For instance take $S=\mathbb A^1$ and $X=S\sqcup\mathbb A^1$, mapping by the identity on the first summand and constantly to zero on the second. Mark $\{0,1\}$ on the second summand. This component has relative cohomology of rank one in degree one only. With $Q_0$ the rational skyscraper sheaf at zero, $K_S=\mathbb Q_S\oplus Q_0[-1]$. Ordinary cohomology in degree zero is $\mathbb Q_S$, but perverse cohomology in degree one is $\mathbb Q_S[1]\oplus Q_0$. The extra skyscraper prevents smoothness.

* **Admissibility.** [Saito’s functor theorems](https://arxiv.org/pdf/1307.2140#page=1) apply to the direct image of the shifted cone of restriction on the reduced varieties. The layer in degree $k+d$ is smooth since its perverse sheaf is $V^k[d]$. Open direct image and zeroth perverse cohomology extend it over a smooth projective compactification, working on affine opens if necessary. [Saito, Theorem 3.27 and the following remark](https://content.ems.press/assets/public/full-texts/serials/prims/26/2/3552/online/10.2977-prims-1195171082.pdf#page=92) give regularity at infinity and admissibility relative to the compactification. [Kashiwara, (1.9.2) and (1.8.2)](https://content.ems.press/assets/public/full-texts/serials/prims/22/5/3317/online/10.2977-prims-1195177264.pdf#page=3) include quasi-unipotence on transverse punctured discs.
* **An independent lattice argument.** On a connected smooth stratum $S$ choose a dense Zariski open $S^\circ$ with local products, and a base point there. The inclusion induces a surjection on fundamental groups. Indeed subdivide a based loop into arcs in complex coordinate balls, move intermediate vertices slightly off the exceptional set inside the overlaps, and join them in each ball off that set. The complex line through two such vertices meets the excluded analytic set discretely inside the ball, so these paths exist. Inserting short paths to the moved vertices and using contractibility of the balls gives a based homotopy in $S$. Thus every loop acts on $V^k$ through monodromy preserving the lattice at the chosen base point. Intersect this lattice with the rational weight subspaces and pass to successive quotients. [Borel’s lemma in Schmid, (4.5)](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/schmid.pdf#page=20) applies to the graded polarizable variations with these lattices. The resulting flat lattice may differ from the integral cohomology modulo torsion of an exceptional fiber.
* **Equality of definable sets.** Subdivide into smooth product strata. The base change map on each stratum agrees with the two stalk evaluations onto the same fiber cohomology and hence is an isomorphism. Full faithfulness for regular connections identifies the two algebraic realizations there. Split the branch domain further into semialgebraic cells. Continue the original class to a point of each cell and then within the cell. Path independence of scalar values recovers the graph from this finite union of permitted branches. The reverse inclusion follows from integral stability. This observation applies to the regular realization supplied by the mixed Hodge module. The irregular connection in item 3 still fails.

This argument is in the manuscript only. The named Lean language uses integral stability. There is no estimate here on the number of pieces needed for the change of hypotheses or on constructing representatives for them.

### Can the marking be closed only in each fiber?

No. The displayed cone in §3.4 uses ordinary $i_*$ for the marking. The [Lean comparison](formal/PeriodRelativeBettiRational/Derived.lean) requires a closed immersion on the total space. Sections 1 and 3.4 now state this. For a locally closed marking one would need $Ri_*$ in general. Even passing **all** the homology tests in the definition of stability cannot justify the ordinary pushforward.

Take $S=\mathbb C$, $X=S\times\mathbb C^2$ with coordinates $(t,y,z)$, and set

$$
Y=\{ty=z(z-1)\},\qquad Z=Y\setminus\{t=0,\ z=1\}.
$$

This is a classical Danielewski surface with one line removed. For the surface and its charts see [Moser-Jauslin and Poloni, §§2–3](https://arxiv.org/pdf/2002.12202#page=3). Every $Z_t$ is closed in $X_t$. The map $(t,w)\mapsto(t,w(tw-1),tw)$ identifies $Z$ with $S\times\mathbb C$. Its inverse uses $w=z/t$ or $w=y/(z-1)$ on the two opens where these formulas make sense. Thus all relative homology groups vanish integrally in every fiber, over every disc and over the pullback of every path. The basis and path tests both pass.

Nevertheless $i_*\mathbb Q_Z$ is the constant sheaf on $Y$ pushed into $X$, since the local complement of the removed line in the smooth surface is connected. Above a disc $D$ centered at zero, cover $Y_D$ by deleting one or the other central line. Each chart is $D\times\mathbb C$ by the calculation above and the symmetry $z\mapsto 1-z$. The overlap is $D^*\times\mathbb C$. Mayer–Vietoris gives $H^2(Y_D;\mathbb Q)=\mathbb Q$, compatibly with shrinking $D$. Since $X_D$ is contractible the displayed shifted cone gives a spurious rank-one stalk in degree three at zero. The genuine fiber group is zero. The point-base example in §3.4 shows the same issue with fewer variables.

## Reading the Lean claims

* [Theorem 1.1](formal/PeriodTheorem11.lean) is closed. [The geometric pair](formal/PeriodGeometricPeriods/Image.lean) includes stability, and a [scalar generator](formal/PeriodGeometricScalar/Graphs.lean) uses a regular realization on a stratum. Arity and degree one label the language. Treating those labels as sharp costs would contradict item 5 above.
* [The restriction](formal/PeriodCommon/Restricted.lean) requires definability in the chosen language and a rescaled analytic cost. [The full conclusion](formal/PeriodLocalPeriods/Results.lean#L235) chooses one filtration and exponent before the input. [The simultaneous estimates](formal/PeriodRealized/Estimates.lean) apply to direct presentations, charted diagrams and real semialgebraic integrals. Quantified cuts can enlarge the format and hence the exponent. The theorem gives no cost for turning arbitrary equations of a singular pair into a suitable diagram.
* [The old Legendre certificate](../../SharpPeriods/LegendreCost.lean) gives an analytic cost. Membership in a smaller geometric language requires another argument. [The separate Lean check](checks/ScopeCheck.lean) proves semialgebraicity and integrability of the density and uses the [geometric integral criterion](formal/PeriodGeometricLanguage/Theorem.lean). It retains the entire main theorem and gives the small elliptic charge for **every** compatible sharp filtration. The separate zero estimate gives a single exponent in $(4d+r+10)^e$ for all input and test degrees. Neither estimate assumes a price for the graph. The public declaration with the old proposition number remains available with its original weaker type.
* The [verification record](../../docs/SharpPeriods.md#verification) distinguishes the archived combined export from the separate example. The latter is outside the export manifest. A kernel replay checks formal terms relative to their definitions and permitted axioms. It cannot establish that an informal hypothesis implies the formal one.

### Does the geometric language contain the intended periods?

* **There are two topologies.** [`CompactSpace X.left`](formal/PeriodGeometricPeriods/Image.lean) means quasi-compactness of the scheme in its Zariski topology. Affine space satisfies it. Homology uses [the topology on complex points](formal/PeriodSchemes/Topology.lean), given in an affine chart by pointwise convergence of characters. With finitely many algebra generators this is the ordinary complex topology. The stratum is smooth of pure complex dimension $d$. The Lean pair does not require separatedness. The compactification argument in §3.4 uses it. [Smooth affine families with empty marking and local products](formal/PeriodGeometricProducts/Theorem.lean) already generate the same definable sets in Lean.
* **The direct image is derived.** [`R`](formal/PeriodRelativeBettiRational/Restrict.lean) is the right derived sheaf pushforward on bounded-below complexes. [`scheme`](formal/PeriodRelativeBettiRational/Derived.lean) computes its value on the [shifted cone](formal/PeriodRelativeBettiRational/Kernel.lean) of the restriction map by relative singular cochains. This identification does not assume stability. The formal proof uses stability to identify the stalks with fiber cohomology and to transport the fiber lattices. The construction does not enforce nonproper base change by definition.
* **Check both signs in the shift.** For the single stratum the two restriction operations in [Beilinson, Bernstein and Deligne, Definition 2.1.2](https://publications.ias.edu/sites/default/files/Faisceaux%20pervers.pdf#page=57) are the identity, and middle perversity there is $-d$. [`support_iff` and `cosupport_iff`](formal/PeriodRelativeBettiPerverse/Structure.lean) place the ordinary cutoff at $n-d$ in both directions. A local system in ordinary degree zero therefore contributes in perverse degree $d$. [`bridge`](formal/PeriodRelativeBettiRealization/Realization.lean) complexifies the degree-$k+d$ layer and identifies it with the ordinary degree-$k$ sheaf shifted by $d$. The [analytic resolution](formal/PeriodAnalyticDR/Resolution.lean) compares this with the shifted de Rham complex. These statements concern locally constant cohomology on a single stratum. They give no description of perverse extensions across a boundary.
* **What multiplicity counts (§7).** [Khovanskii, §5.2, Theorems 1 and 2](https://www.math.toronto.edu/askold/1982%20Arnold%20Vol%201%20english.pdf#page=3) identify the local mapping degree with the dimension of the local algebra at an isolated zero of a square holomorphic system. The Lean multiplicity statement uses nearby regular fibers. The comparison to the algebraic length is external.
* **Lateral faces and the degree exponent (§7).** The revised proof excludes all moduli attained on the two cuts and all levels of length at least $b$ in the open band. Their total measure is less than $b$ by coarea. A remaining regular level meeting the smaller polydisc would have a compact component of diameter less than $b$, yet its image must cover a circle of diameter greater than two. The central disc includes zero and has only an outer cut. The new threshold $b^2/(256q)$ gives $M\le K_0 q^2$ and a one-step count $13K_0^2(d+2)^{4e}$. The [checks](checks/check_constants.py) verify the numerical margins. See the [annular argument](../sharp-ln/REVIEW.md#4-can-one-omit-just-one-reciprocal-coordinate) and the [independent proof of cancellation on singular closures](../sharp-ln/REVIEW.md#2-can-all-flags-through-a-collapsed-face-be-discarded). Both papers use these same arguments. Lean uses a [related circle argument](../../SharpLN/LateralEscape.lean) with different estimates.
* **Regularity reaches infinity.** [`RegularSingular`](formal/PeriodAlgebraicBundle/Traits.lean) tests algebraic curves at their [discrete valuations](formal/PeriodCurveTest/Trait.lean). The generic point maps to the stratum. The closed point need not. A finitely generated full submodule of the pulled-back vector space is a free lattice over the valuation ring. It must be stable under the Euler operator. See [Deligne’s criterion as stated by André, Theorem 1.1.1](https://arxiv.org/pdf/math/0701895#page=2) and the [formal construction of places from arcs](formal/PeriodCurveTest/ArcPlace.lean). For $\nabla=d-i\,dx$ take $u=1/x$ and $R=\mathbb C[u]_{(u)}$. Every rank-one lattice is $u^rR$. The pulled-back operator sends $u^r$ to $u^r(r+i/u)$, outside the lattice. For $\nabla=d-i\,dx/x$ the residue on $x^r\mathbb C[x]_{(x)}$ at zero is $r-i$. This fails the stronger [rational spectrum condition](formal/PeriodNearby/Lattice.lean), proved for the [geometric realization](formal/PeriodRelativeBettiRealization/Canonical.lean).
* **Neither the choice nor the path condition is vacuous.** [`constructed`](formal/PeriodGeometricLanguage/Canonical.lean) provides a regular realization for every permitted pair. [`travels`](formal/PeriodRelativeBettiLocal/Paths.lean) gives exactly one end class for each path and start class. The implication in [`From`](formal/PeriodGeometricPeriods/Branches.lean) therefore tests an actual value. [`Window.atPoint`](formal/PeriodGeometricScalar/Domain.lean) requires coordinates that identify the points in the part of the affine open being used.

One check on the **whole language** uses the [integral criterion](formal/PeriodGeometricLanguage/Filtration.lean). It gives definability of $\int_1^t dx/x=\log t$ for $t>1$. This graph is not semialgebraic. In any finite sign description, each graph point would have to lie on at least one nonzero test polynomial's zero set, since the graph has empty interior. Their product would give a nonzero polynomial $P$ with $P(e^s,s)=0$ for all $s>0$. Dividing by the highest occurring power of $e^s$ forces its nonzero polynomial coefficient to tend to zero at infinity. Thus the expansion cannot reduce to the real field with empty generators. Geometrically the logarithm uses the pair $(\mathbb G_m,\{1,t\})$ and the segment from $1$ to $t$. This argument is an independent mathematical test. The separate Lean test [`legendre_positive`](checks/ScopeCheck.lean) checks positivity and graph membership at **every** $0<v<1$ in the elliptic example.

### Which numerical assertions are formalized?

Write $U_j(N)=L_0^{\circ j}(2^{20}+N)$ as in [`Counts.upper`](formal/PeriodCounts/Integral.lean). The bounds below come from the separate Lean proof. In each row $j$ is a sufficient number of iterations. Minimality is unknown.

| Input | $j$ | What must be supplied |
| --- | ---: | --- |
| [Real integral](formal/PeriodCommon/Direct.lean) | 255 | A bounded sign description of the joint graph of the density on its fiber. The graph is taken on the absolute integrability locus. Both this graph and the projected locus have costs. |
| [Direct form or relative forms](formal/PeriodIntrinsic/Branches.lean) | 542 | A bounded incidence description and form atlas, relative identities, cuts and continuation. Degree zero requires vanishing on the marking and no correction form. |
| [Embedded diagram](formal/PeriodCommon/Diagrams.lean) | 538 | The embedded geometry and a pairing agreeing with the given integrals. |
| [Diagram in charts](formal/PeriodDiagramAtlas/Template.lean) | 630 | Bounded node, arrow and atlas descriptions, validity on the slots used and the cocycle identities. |

The [formal polynomial trees](formal/PeriodDomains/Syntax.lean) bound each tree, number of distinct tests and size of each exponent separately. A real constant can occupy one node. The paper uses a total description length and charges digits of integers. Its $N$ bounds the separate counts for the stated real encodings. No verified parser translates arbitrary algebraic input into these records. In both [direct](formal/PeriodIntrinsic/Family.lean) and [charted](formal/PeriodDiagramAtlas/AtlasInput.lean) presentations the pairing defaults to zero outside its valid inputs. The bounded syntax implies the required semialgebraicity, and the estimates require every slot used on the graph to be valid. On those slots the pairing is characterized by actual integrals. [`Initial.continuation`](formal/PeriodCycles/Continuation.lean) shows that path-independent values with transport imply the weaker existential endpoint condition sufficient for the estimates.

One [primitive recursive exponent](formal/PeriodReduct.lean) works with the same filtration at all sizes. The [unquantified graph charge](formal/PeriodCommon/Diagrams.lean) has analytic degree $(K+3)(D+K+2)^{1000^{b+a+2}}$ and sharp degree $D$ at format $K=U_{630}(N)$. With $r$ extra quantified coordinates the sharp format can instead be $\max\{K,b+a+r\}$. The [zero locus](formal/PeriodDomains/Consequences.lean) projects away slots and outputs. [`b₀`](../../SharpLN/Filtration.lean#L151) counts all its connected components, with infinity allowed, even in higher parameter dimension. These estimates also hold with the larger format $U_{917504}(N)$ by monotonicity. This consequence supplies no independent bound on the length of the paper's records.

### Can one filtration give all these degree bounds?

There are two traps in transferring the manuscript's estimates. First, a graph of low analytic cost has to be **definable in the period reduct**. The volume approximation proves this for semialgebraic integrals. The transported basis and diagram arguments reduce the other priced graphs to these integrals. Second, arbitrary ambient cells may fail to be definable in a reduct. Even a decomposition compatible with the whole plane could use the graph of the exponential, unavailable in the reduct to the real field.

Here is the check on §§2.2 and 4.7. At format $A=A_T$, with $k=a+b$ and $Z=(D+A+2)^{1000^{k+2}}$, the sign descriptions of **all** retained cells cost at most $3Z$ in degree. Copying one value graph per cell adds at most $AZ$. For $D\ge1$ this is covered by $(3D)^{q(A)}$ where $q(F)=4(F+3)(1000^{F+2}+2)$. This comparison uses $D+A+2\le(D+2)^{A+2}$ and $k\le A$. For quantified cuts take $F\ge\max(A,k+r)$ in this comparison. At fixed format the degree change $d\mapsto(3d)^{q(F)}$ is superadditive and it is increasing in format. It therefore works simultaneously for unions, intersections and free coordinates. Degree zero remains reserved for the full and empty sets.

The resulting filtration lives on the reduct. Apply [Binyamini, Novikov and Zak, Definition 1.31, Theorems 1.35–1.36 and §1.8](https://arxiv.org/pdf/2209.10972#page=11) there. Lemma 2.2 retains the original costs by admitting both classes of leaves. After constants are removed an expression of positive degree $d$ contains at most $d$ charged leaves, and each path adds at most $F$ free coordinates. Reducing each input separately into the filtration with sharp cells keeps the degree of **each** resulting cell independent of the number of inputs. This argument uses no inverse of $K$ and settles neither the optimal degree nor the optimal format.

### What is the price of the smaller degree?

**A forced lower bound even for polynomial equations.** With $F,d\ge1$ let $M=(3d)^{q(F)}$. The complement in the line of the zero set of $\prod_{j=1}^M(t-j)$ has $\Psi$-cost $(1,M)$. It is semialgebraic. The rule defining $\Xi$ gives it cost $(F,d)$ and $\Omega$ retains that cost. There are $M+1$ components. Hence the final integer exponent in §1 must be at least
$$1+\lfloor q(F)\log_{d+2}(3d)\rfloor.$$
At $d=1,F=11$ this already gives $56\cdot10^{39}+113$. At format $1$ in $\Psi$ alone even the exponent $1$ suffices. Each expression there is finite or cofinite on the line with at most $D$ exceptional points, by the polynomial roots and the operation rules. There are no nonpolynomial leaves of format one. This example rules out transferring the best initial exponent unchanged. The lower bound is specific to this way of rescaling a whole language.

Projection makes the lower bound stronger. In §4.7 use $g=f^{\circ 2q(F)}$ of degree $m=4^{q(F)}$, where $f(x)=4x(1-x)$. For $H=2^{F-1}$ the root test $g^{\circ H}(x)=1/2$ has $m^H$ distinct real roots. Repeated intersection and projection in $F$ variables cost at most $Hm\le6^{q(F)}$ in $\Psi$. The complement has degree at most $2$ in $\Omega$. Consequently $e(F)\ge 2^{F-1}q(F)+1$. This reuses the iteration proof in §4.6 without its cylindrical partition. See [the companion review](../sharp-ln/REVIEW.md#can-the-component-polynomial-have-small-degree) for a matching optimal exponent of $2^{F-1}$ for the **unrescaled** expression filtration on polynomial leaves alone. Neither paper establishes an optimal exponent in the presence of analytic leaves.

The [Lean admission rule](formal/PeriodCommon/Restricted.lean) is different. Taking $A=k=F$ there, the same argument with $M=(F+3)(d+F+2)^{1000^{F+2}}$ gives $G(F)\ge 1+\lfloor\log_{d+2}M\rfloor$ for the [formal component bound](formal/PeriodReduct.lean). These are consequences on paper.

**Explicit estimate for the oval.** For this particular set neither of those universal exponents is necessary. Use the logarithmic derivative of the positive elliptic integral (compare [Bianconi, §§3.2 and 4.4](https://arxiv.org/pdf/1611.06090#page=10)). The logistic substitution gives a Pfaffian chain on the entire real line with three entries of differential degree two. [Khovanskii's theorem in Gabrielov and Vorobjov, Theorem 3.1](https://www.math.purdue.edu/~gabriea/GV02.pdf#page=6) then applies on all of $\mathbb R^3$. Count regular roots at two opposite small levels to include multiple zeros. Add the possible whole intervals on which the test vanishes. Section 2.3 gives
$$b_0\le 2d+1+8d(d+1)r(2d+r+5)^3.$$
The [calculator](checks/period_bounds.py) evaluates this expression. The [finite test](checks/check_new.py) checks the Riccati substitution by power series and the numerical factors by the general Pfaffian formula. Lean proves existence of a common exponent. It does not prove this polynomial estimate.

**Changing the cycles defeats this estimate on uncharged cuts.** Take $p(t)=t$, $q=1$ and choose $C>2\pi m$. For $j=1,\ldots,m$ solve $4j\mathrm K(t_j)=C$ in $(0,1)$. The solutions exist and are distinct since $\mathrm K$ increases from $\pi/2$ to infinity. On disjoint small intervals about these points take $j$ times the oval. The linear test $y-C$ has $m$ simple zeros. A bound independent of the cuts would fail even for integral cycles. The estimate above fixes the oval for the whole domain.

**Changing the differential system can also defeat uniformity.** In §3.7 we give a real version of [Binyamini, Novikov and Yakovenko's Euler example and height convention](https://arxiv.org/pdf/1108.1847#page=6). A rank-two system of fixed degree with trivial monodromy and bounded coefficients in its monic presentation has $2m-1$ zeros of one component on $(-1,1)$. The entry $m^{-2}$ has unbounded rational height. The lemma on covering by polydiscs charges these descriptions. Arbitrary numerical slots in the period estimate enter by substitution into an already fixed system.

## Earlier work

The introduction, §§2.2–3.4 and §4 now separate the following claims.

| Object | Earlier result and the distinction that matters |
| --- | --- |
| What was asked | [Novikov, p. 44](https://ims.nus.edu.sg/wp-content/uploads/2025/11/2025_6-Model-Theory-Scientific-Report-v2.pdf#page=44) asks about Abelian integrals and periods. The paper answers the scalar branch interpretation. It makes no priority claim for a general period relation. |
| Sharp filtrations | [Binyamini, Novikov and Zak, Definitions 1.9, 1.39 and Theorems 1.35–1.36](https://arxiv.org/pdf/2209.10972v2) supply the axioms and the enlargement with sharp cells used in Lemma 2.2. The requirement that individual cell costs be independent of the number of inputs is retained. The corresponding Lean statements concern the concrete analytic structure and its reducts. |
| Abelian integrals | [Binyamini, Novikov and Yakovenko, Theorems 3.7 and 4.1](https://arxiv.org/abs/1108.1847) distinguish rational expressions from linear combinations. [Binyamini and Dor, Theorems 3–5](https://arxiv.org/abs/1108.1846) discuss the Petrov–Khovanskii linear estimate and give explicit uniform bounds. [Dong, Liu and Sun, Theorem 1.1](https://arxiv.org/abs/2612.22725v1) claim polynomial dependence on both planar degrees. In this paper the fiber and form description enters the format, which enters the exponent. It does not imply that uniform planar dependence. |
| Period matrices and quotient-valued maps | [Bakker, Klingler and Tsimerman, Theorem 1.3](https://arxiv.org/abs/1810.04801) and [Bakker, Brunebarbe, Klingler and Tsimerman, Theorem 4.4](https://arxiv.org/abs/2006.12403) give definability results for pure and mixed period maps. [Bakker and Mullane](https://arxiv.org/abs/2201.02144), [Esnault and Kerz](https://arxiv.org/abs/2506.07498) and [Binyamini, Proposition 52 and Remark 53](https://arxiv.org/abs/2405.16963) explain which comparison and flat-section results are already available. The cost here concerns specified scalar branches. No estimate is given for passage to an arithmetic quotient. |
| Topological and algebraic comparison | The stratum argument invokes [Nagata compactification](https://stacks.math.columbia.edu/tag/0F41), [Thom’s first isotopy lemma as proved by Mather](https://doi.org/10.1090/S0273-0979-2012-01383-6), [Saito’s mixed Hodge modules](https://ems.press/journals/prims/articles/3552) and [the stability and functor theorems](https://arxiv.org/abs/1307.2140). [Fernández de Bobadilla and Kollár, §5](https://www.centerofmath.org/journalofsing/volume5/bobadilla-kollar.pdf#page=2) give a related multiple-fiber example for elliptic surfaces. [Katz, Theorem 14.3](https://web.math.princeton.edu/~nmk/old/nilpconn.pdf#page=57) explicitly attributes the open local monodromy theorem to Deligne. |
| Parameter integrals | [Lion and Rolin](https://www.numdam.org/articles/10.5802/aif.1637/), [Comte, Lion and Rolin](https://doi.org/10.1215/ijm/1255984698), and [Cluckers and Miller on stability](https://arxiv.org/abs/0911.4373) and [integrability loci](https://doi.org/10.1093/imrn/rnr133) precede the definability assertion in a larger analytic language. The questions here are membership in the period expansion and costs in its common filtration. |
| Analytic estimates | [Gabrielov and Khovanskii](https://www.math.purdue.edu/~gabriea/noether.pdf), [Binyamini on multiplicities](https://arxiv.org/abs/1406.1858), [polynomial estimates for foliations over number fields](https://arxiv.org/abs/2009.00892), and [log-Noetherian functions](https://arxiv.org/abs/2405.16963) concern different forms of multiplicity or zero counting. [The companion manuscript](../sharp-ln/README.md) shares the boundary and zero-count arguments. The Lean proof uses its formalization. |

## Degree cutoff and rank

The most consequential assertion in (4.3) concerns the **kernel**. [Scheiblechner, Theorem 1.1](https://arxiv.org/pdf/1203.5706#page=3) already bounds the degrees of representatives on smooth affine varieties. His [finite Čech complexes](https://arxiv.org/pdf/0905.2212#page=19) underlie [Urbanik’s projective Gauss–Manin calculation](https://arxiv.org/pdf/2109.07663#page=11). Here a list of representatives spanning de Rham cohomology would only establish surjectivity. At the prescribed cutoff every exact representative must also have a primitive within the pole allowance. [Pardini, Proposition 1.2](https://www.numdam.org/item/ASNSP_1998_4_26_4_719_0.pdf#page=5) gives a character decomposition for smooth abelian covers. The extension to logarithmic forms along infinity and the degree bound need the arguments in §4.4.

### An obstruction at infinity

Take $P_0=1-x^2-y^2$ and $Q=y+g(x)$ with $g=2+x^8+x^6$. The strict upper bound on the ball holds since $Q-P_0\ge 1+y+y^2>0$. The graph $Q=0$ meets the conic in 16 distinct affine points. Indeed $F(z)=(2+z^4+z^3)^2+z-1$ is monic, $F'\equiv1$ modulo 2 and $F(0)=3$, so $F(x^2)$ is squarefree in characteristic zero. The projective degree-eight equation is singular at $[X_0:X_1:X_2]=[0:0:1]$.

Write $[y^j]$ for coefficient extraction and take missing terms to be zero. At cutoff $t\ge0$, the equation $b_y=(y+g)c_Q-g'b_x$ gives $[y^{t+1}]b_x=0$ since $g'$ is nonconstant, and $[y^{t+1}]b_y=[y^t]c_Q=C$. Write $[y^t]b_x=a+dx$. Both $[y^t]b_y$ and $[y^{t-1}]c_Q$ have degree at most one in $x$. Their difference is $Cg-g'(a+dx)$. The coefficients of $x^8,x^7,x^6$ give $C=8d$, $a=0$, $C=6d$, so all three scalars vanish. The $y^{t+2}$ coefficient of tangency to $P_0$ then gives $[y^t]c_0=0$.

Consequently the coefficient of $y^t$ kills all allowed boundaries and the entire image from any smaller cutoff. On the smooth affine cover the unrestricted polynomial calculation still works. A finite basis of cohomology has representatives of some bounded degree $T$. For each $t>T$, the form $y^t\theta$ is cohomologous to $f\theta$ with $\deg f\le T$. Their difference is exact and its polynomial coefficient has $[y^t]=1$. Thus the truncated map has a nonzero kernel at **every** large cutoff. The projective transversality test in the paper rejects this example.

### Checking the argument under its stated hypotheses

* Transversality includes infinity $H$ and all labels at once. A loss of homogeneous degree in an affine input puts $H$ in its homogenized branch divisor and fails the test. No stratum can have more than $m$ incident labels. In the character negative on every flip, local factors $y_i$ cancel the logarithmic poles along the branch coordinates, leaving the pole at $H$ as in (4.4).
* Put $\delta=\sum_i d_i$, including $d_{l+1}=e$. In the residue filtration each complete intersection costs at most $2\delta+1$ of twist in the Koszul resolution. Symmetric powers of its conormal bundle cost at most $m(2\delta+1)$ more. At $k_0=(2m+4)(\delta+1)$ the smallest twist used in the ambient Euler sequences is at least $\delta+m+3>m$. This works with arbitrarily many moving labels. The successive positive pole layers contract by the normal Euler field divided by minus the pole order. Acyclicity thus permits calculation by global sections of a complex already computing open de Rham cohomology.
* Each component over $H$ dominates $H$ and the cover is generically étale there. In a logarithmic tangent frame the components of the contracted field are $z b_a$ for $z=1/x_m$. Cancellation between the $b_a$ cannot improve the pole order. This recovers both bounds, $t=k+\delta-m$ and $t+1$, including the full space of primitives.
* A maximal minor with $r$ derivative columns has degree $2\delta-r$ when nonzero. Homogeneous spanning through $L=2(m+1)\delta$ supplies the lifts without a search for a stabilization degree. Differentiation raises the polynomial degree by at most $B=L+4\delta$. In the 22-unit connection calculation the two boundary spaces are independent. The common monomial complement is selected **after** computing both, and the last list of independent reductions uses it. The initial spanning minor, subsequent pivots and denominators must all be excluded before specialization. Closure of the universal value graph must precede coefficient substitution.
* [Katz and Oda, pp. 203–209](https://www.its.caltech.edu/~matilde/GaussManinKatzOda.pdf#page=5) explain the connecting map and the Lie derivative. For the column of basis forms the differentiated form in row $\nu$ has coefficient row $(A_j)_{\nu,*}$. Pairing with a flat homology functional therefore gives $\partial_jv=A_jv$. [Deligne, II.6.13–14 and II.7.6–9](https://publications.ias.edu/sites/default/files/Number9.pdf#page=109) applies because the compactification and its divisor at infinity are smooth over the selected parameter open. The [local monodromy theorem](https://web.math.princeton.edu/~nmk/old/nilpconn.pdf#page=57) is applied on curves.

### An independent dimension in every fiber

For $m\ge1$ let $a_i=2d_i$ for all $p=l+2$ branch labels. The following calculation uses ordinary and compactly supported cohomology over $\mathbb C$. It makes no use of the polynomial quotient.

1. On the projective multicover $Y$, stratify the ramification locus by the first label with vanishing square root. Each stratum is fixed pointwise by a flip on which $\chi=-1$. Its compactly supported cohomology in this character is zero. By the exact sequences for the successive closed unions the same holds on the whole ramification locus, and likewise after restriction to $H'$ or $V$.
2. Removing ramification from $Y$ leaves a smooth affine variety, finite over the complement of a positive-degree hypersurface in projective space. Its ordinary cohomology vanishes above $m$ by algebraic de Rham comparison on affines. Duality kills compactly supported cohomology below $m$. By step 1 this proves vanishing of $H^j(Y)_\chi$ for $j<m$. Duality on smooth compact $Y$ gives vanishing for $j>m$ because the flips preserve orientation and $\chi$ is self-dual. The same proof on $H'$ gives concentration in degree $m-1$ (for $m=1$, $H'$ is finite). The exact sequence for $H'\subset Y$ now concentrates $H_c^j(V)_\chi$ in degree $m$. So does duality for $H^j(V)_\chi$.
3. Over each contractible cell of the affine branch complement the free cover gives a regular representation on its sheets. The $\chi$ multiplicity is one. By additivity and step 1 the compactly supported Euler characteristic in this character equals that of the affine branch complement.
4. Include the label $H$ of degree $a_H=1$. The intersection for a set of labels $J$ has Euler characteristic

   $$
   [z^m]\,(1+z)^{m+1}\prod_{j\in J}\frac{a_jz}{1+a_jz}.
   $$

   Indeed, $z$ represents the hyperplane class. The Euler and normal bundle sequences give the tangent Chern class $(1+z)^{m+1}/\prod_{j\in J}(1+a_jz)$. The class of the intersection is $\prod_{j\in J}a_jz$. Integrate the top Chern class by Chern–Gauss–Bonnet. See also [Hirzebruch’s formula in Ewing and Moolgavkar, Theorem 1](https://scispace.com/pdf/euler-characteristics-of-complete-intersections-4e2hhsuocs.pdf#page=1). For $|J|>m$ the coefficient vanishes. Inclusion-exclusion gives one factor $1/(1+a_jz)$ per label. The factor for $H$ cancels one $1+z$.

Multiplication by $(-1)^m$ now gives

$$
\dim H^m(V)_\chi=[z^m]\,(1-z)^m\prod_{i=0}^{l+1}(1-a_i z)^{-1}.
$$

This predicts $7$ for degrees $(2,6)$ on the line, $65$ for $(2,8)$ in the plane and $125$ for $(2,2,10)$ in the plane. The dimension is positive in this construction. Indeed substituting $z=w/(1+w)$ in the coefficient residue gives $[w^m]\,(1+w)^{p-1}\prod_i(1-(a_i-1)w)^{-1}$. This test alone cannot certify the existence of primitives within a cutoff.

## Independent surface calculation

Equation (4.3) is central to the manuscript. The [Lean moment equations](../../docs/SharpPeriods.md#flat-equations-for-weighted-volumes) use a different presentation. The earlier curve and surface tests both took $l=0$. To test the extra sign condition in the branched cover, take

$$
 P_0=1-x^2-y^2,\qquad P_1=1-2x^2-3y^2,\qquad Q=10+x^{10}+2y^{10}.
$$

Here $Q>P_0P_1$ on the closed unit ball. The three curves and the line at infinity meet transversely as a labeled arrangement. The conics intersect at $x^2=2,\ y^2=-1$, where $Q=40$. Their points at infinity are distinct from each other and from those of $Q$. For a conic $Ax^2+By^2=1$, put $z=x^2$, $w=y^2$. Neither coordinate vanishes on the intersection with $Q$. A tangency would imply $(z/w)^4=2A/B$ and $10+2w^4/B=0$. For a real fourth root, $w$ is real. For a purely imaginary root, $|w|=|Az/w+B|^{-1}<1/B$. Both are impossible. The degree-ten curve is smooth and meets infinity in ten distinct points.

**Topological prediction.** The affine curves have Euler characteristics $0,0,-80$ by the plane genus formula. Their pairwise intersections have sizes $4,20,20$. Inclusion-exclusion gives $1+80+4+20+20=125$, in agreement with the general calculation above.

**Algebraic test.** The [surface script](checks/check_surface.js) stacks the tangency equations $E$ and the output $D=2\,\mathrm{div}\, b-\sum_i c_i$. The dimension of the boundary space is $\mathrm{rank}(E,D)-\mathrm{rank}(E)$. It reruns the earlier two-label case and gives the following results with three labels.

| Cutoff $t$ | Constraint rank | Stack rank | Boundary dimension | Quotient dimension |
| ---: | ---: | ---: | ---: | ---: |
| 69 | 8,496 | 10,856 | 2,360 | 125 |
| 139 | 31,631 | 41,376 | 9,745 | 125 |

Reduction modulo $10007$ gives **lower bounds** on the rational ranks. The constraint matrix has full row rank. To bound the stack rank from above, put $G=P_0P_1Q$. Each $r$ of degree at most $t-12$ gives a kernel vector by

$$
 b_1\,dy-b_2\,dx=G\,dr+\tfrac12 r\,dG.
$$

The degree of $b$ is at most $t+1$. Reducing modulo each factor shows tangency, so polynomial $c_i$ of degree at most $t$ exist. On the cover division by the product of the three roots gives an exact one-form. Thus $D=0$. If $b=0$ then $d(r^2G)=0$, which forces $r=0$. This provides $\binom{t-10}{2}$ independent kernel vectors, giving the exact matching stack bound. Appending the monomials through degree $69$ to the output block raises the modular rank by $125$ at each cutoff. Since the original ranks are already known in characteristic zero, the monomials span both rational quotients and inclusion is an isomorphism.

Ranks alone might miss a sign error. For each cutoff the script also takes $r=x^{t+2-\deg G}$ and independently expands twice the displayed one-form and the corresponding $c_i$. It multiplies this vector by the same integer columns used in the rank calculation, with exact integer arithmetic. The divergence is nonzero and both blocks of the product vanish. Reversing the sign on $\sum_i c_i$ or on the constant term in $-c_iP_i$ makes the test fail. The two-label calculation uses the same test with its product $G=P_0Q$.

## Remaining risks

* **Size bookkeeping in §4.6 and Appendices B–C.** The [index test](checks/check_index.py) passed with 36 operation rows, 140 call sites and 268 rejected mutations. The 917,504 iterations bound a particular representation of the records, under the claimed bounds for each stage. The test cannot detect a missing geometric procedure or an unbounded dependency between calls. The double-exponential obstruction concerns the common cylindrical partition of all slots. Even the constant period can occur in that example.
* **The analytic reduction in §§5–10.** The [arithmetic tests](checks/check_constants.py) pass for the strip estimates. They do not verify the oriented boundary identity, the regular-zero perturbations, or the projection and complement arguments. The [log-Noetherian review](../sharp-ln/REVIEW.md#four-attempts-to-break-the-analytic-proof) tests the common analytic argument. Agreement between the two manuscripts offers little independent corroboration.
* **The geometric comparison in §3 and Appendix A.** The paper invokes a mixed Hodge module direct image. Lean constructs the regular realization on smooth strata and makes [more limited claims for mixed data](../../docs/SharpPeriods.md#mixed-hodge-data). A uniform size bound for the auxiliary diagram of a singular input and a general Lean implementation of Saito’s theory remain outside the result.
* **The differential calculation in §4.4.** The [curve test](checks/check_new.py) compares all seven derivative rows under two lifts and two cutoffs. The two surface tests address ranks, inclusion and a sign in the boundary formula. They leave the general logarithmic pushforward, acyclicity estimate and compatibility with Gauss–Manin differentiation to the proof.
* **Priority and publication.** The source comparisons establish specific overlaps and clarify the proposed contribution. They cannot establish an exhaustive priority claim. This review is internal.

---

## Historical reviews

The earlier reports below predate the completed Lean supplement. Their status statements, draft numbering and literature comparisons describe the versions then reviewed. See the [current proof guide](../../docs/SharpPeriods.md) for the formal claims and their limits.

### Does the second count give 12?

Yes. In the [previous draft](https://github.com/agerko1729/o-minimality/tree/3d7e885a1bae872bae79473d9acb3c68ce23285d/papers/sharp-periods), writing had index 2 and the final pair was $(9,99)$. At $t=2^{20}+N$, this gives $L_{11}^{\circ99}(t)\le L_{12}(t)$ because $99\le t$. The index 24 in that draft was sufficient but unnecessarily large.

### The new bound

Lemma 4.5 now gives

$$
 A_T=N+2+s(T)\le L_0^{\circ917504}(t)\le L_1(t).
$$

The proof uses a different construction. In the tables a unit means 4,096 iterations of $L_0$. Only lists of independent calls receive the same input throughout. They cost one call plus one unit for the entire output list. The final count is $2+\max(55,83)+138+1=224$ units. The smaller fixed-iteration bound works everywhere $K(N)$ occurs in the graph estimates. The [calculator](checks/period_bounds.py) offers both bounds. Neither is a period evaluation algorithm or an estimate of its running time.

#### What the readers checked

Three AI readers independently examined the previous proof. Three independent readings of the revised source covered the following operations, in which later steps depend on earlier outputs.

- **Triangulation.** Project polynomial tests for the roots and their pairwise midpoints. Ties and signs are constant on each connected product used in lifting. The estimates count degrees and logarithmic coefficient norms on a branch before counting all branches. Flags are bounded by dimension.
- **Local alterations.** Bound the total degrees and the number of rounds before processing the divisions. In each chart path the number of variables has an independent bound. The degrees, number of entries and logarithmic coefficient norms can grow by bounded powers along the path. Generator choices on different charts contribute to branching.
- **Diagram cycles.** For each sample fiber, bound the complexity of individual simplex maps by words in continuous operations. Affine precompositions may initially have arbitrary stochastic columns. A closed condition permits straight homotopies in the finite complex. Compactness gives one radius before any table is built. Actual rational affine maps then admit a finite list, and the number of arithmetic operations on the coefficient vectors has a bound independent of coefficient magnitudes. The reduction keeps the connecting image from degree $k+1$.

The final revision explicitly truncates polynomials whose fiber degree drops, distinguishes intrinsic dimensions from the number of vertex coordinates, and specifies which minors are discarded in a branch calculation. It gives the induction for the lengths of simplex maps, allows every compatible vertex tuple when proving compactness, and keeps the old chain available for both transport corrections. For comparison with earlier parametrized triangulation algorithms see [Banerjee and Basu, §3.2.3](https://arxiv.org/pdf/2407.13586v2#page=21).

#### Scope of the lower bound

The construction sums budgets over a common cylindrical partition of the original coefficient coordinates. Tests encoded by the cardinalities of zero-dimensional nodes force every ordering to have at least $2^{2^{n-2}}$ cells for some templates of size polynomial in $n$. The proof adapts the iteration method of [Brown and Davenport](https://doi.org/10.1145/1277548.1277557). This excludes index zero for the specified budget. It gives no lower bound for optimal descriptions of the period graphs.

#### What the checker verifies

The [index checker](checks/check_index.py) reads the 36 operation rows in the TeX. It checks 140 call sites counting both alternatives, 19 bracketed lists, 72 writing calls with 188 items, the preceding calls that prepare the lists and the two forms of the bound. Its mutation test rejects 268 individual errors. It does not check the proofs of the seven direct bounds or show that the operations construct the asserted graphs. Those questions require the arguments in the paper.

### Earlier review and revisions

Four AI readers independently assessed the same source in the fourth round. Three returned to check specific revisions.

| Issue raised | Response in the draft |
| --- | --- |
| A section of a Gauss–Manin bundle may have no global differential form representative, even for a smooth projective fiber. | Theorem 1.1 separates the existence of the sharp filtration from the estimate for a specified presentation. Section 1.1 illustrates this on the projective line. Covers, diagrams, cocycles and branch cuts are charged. |
| The estimate using 16 preparatory operations and 4,096 batches depended on informal fixed counts. | The earlier revision gave a bounded maximum and estimates for groups of operations. The current §§2.4 and 4.6 and Appendices B–C give a direct size bound throughout. |
| A raw count of polynomials can conceal many quantified variables. | Section 4.7 charges the largest number of quantified real coordinates in a prenex formula. This can increase the final format and the exponent of the zero bound. |
| The treatment of annuli, rank and subsequences left a few conventions implicit. | Section 7 illustrates the two cuts and explains the infinite tail. Section 8 specifies the tangent spaces on which ranks are computed. Section 10 fixes which bases are open along the subsequence. |
| The introduction gave too little credit for earlier results and did not distinguish several notions of degree. | Section 1.2 compares the main claims with those results. Citations also appear at the relevant reductions and estimates. |

### Claims that still warrant close scrutiny

- **Lemma 4.5.** The construction has no verified implementation. The crucial step for a diagram is showing that every new simplex map needed for a reduction lies in the families used to choose the radius on that sample fiber.
- **Theorem 7.1.** One phase count can replace arbitrarily many annuli only after excluding lateral boundary points. Complexifying the two conjugate expressions with shared radial variables lowers the induction height from $2^s n$ to $2^{s-1}(2n-1)$.
- **Theorem 8.1.** Interior component bounds alone do not control projections of arbitrary differences of sets. Sections 9–10 project individual cells and pass to compact limits. Sharp cylindrical decomposition inside the reduct uses a separate [theorem of Binyamini, Novikov and Zak](https://arxiv.org/pdf/2209.10972v2#page=12).
- **Literature and scope.** The ambient proposition would imply the restricted Noetherian assertion in [Binyamini and Novikov, Conjecture 29](https://ems.press/content/book-chapter-files/33165#page=15). The paper treats the global connection case of their Q-function question. It leaves open the full [log-Noetherian Pfaffian conjecture](https://arxiv.org/pdf/2405.16963v1#page=8). A [December 2026 planar preprint](https://arxiv.org/abs/2612.22725v1) claims polynomial dependence on the degrees of the Hamiltonian and the differential form. The polynomial dependence in (1.3) is in the parameter and test degrees for fixed presentation size.

The readers found no counterexample within the stated scope. The earlier reservation about the fixed index motivated the separate review above.

The review also compared the shared arguments with the [companion manuscript](https://github.com/agerko1729/o-minimality/tree/ade139c338ec91cee69dcf8412bd0aa5afc3d408/papers/sharp-ln). Section 1.2 now identifies the common methods, including the oriented incidence count and its use on Noetherian chains. The period proof does not require the companion's claims on variable annuli or Pfaffian extensions.

### Computations

The [scripts](checks/) use integer or rational arithmetic. The zero-count script verifies seven inequalities in the proof of Theorem 7.1 and the induction height and final count. Another compares the seven Gauss–Manin derivative rows of a curve under two lifts of the parameter derivative at both cutoffs. It also checks 56 triangular examples attaining the rank-minus-one bound, the rescaling arithmetic, the two symbolic bounds and the cylindrical example with two to five slots.

#### Surface test for the character quotient (4.3)

The [surface script](checks/check_surface.js) uses $P_0=1-x^2-y^2$ and $Q=2+x^8+y^8$. Write $E$ for the coefficient matrix imposing $b\cdot\nabla P_i=c_iP_i$ for both polynomials. Let $D$ represent $2\operatorname{div} b-c_0-c_1$. Stack the two matrices vertically. The boundary dimension is the excess of the stack rank over the rank of $E$.

| Polynomial cutoff | Rank of $E$ | Stack rank | Boundary dimension | Quotient dimension |
| ---: | ---: | ---: | ---: | ---: |
| 51 | 3,315 | 4,628 | 1,313 | 65 |
| 101 | 11,565 | 16,753 | 5,188 | 65 |

The script computes lower bounds on the rational ranks by working modulo 10007. The first matrix has full row rank. For the stack, put $G=P_0Q$. Each polynomial $r$ of degree at most $t-8$ gives a kernel vector by

$$
b_1\,dy-b_2\,dx=G\,dr+\tfrac12 r\,dG.
$$

The resulting vector is tangent to both branch curves and determines the two quotients $c_i$. Dividing the displayed identity by $y_0y_1$ on the cover gives the exact form $d(r y_0y_1)$. The map from $r$ is injective since $r^2G$ is nonconstant for every nonzero $r$. This yields the matching upper bound. The monomials through degree 51 added to the $D$ block span the quotient at both cutoffs, so the inclusion gives an isomorphism.

There is an independent check. The two projective curves are smooth and meet transversely at 16 points, all affine. Their respective affine Euler characteristics are $0$ and $-48$. The character taking both flips to $-1$ has rank one over the complement and zero stalks on the branch curves. Its compactly supported Euler characteristic is therefore $1-0-(-48)+16=65$. Duality gives the same ordinary Euler characteristic. The splitting of the direct image of the structure sheaf into the trivial bundle and negative twists gives connectedness of both the projective surface and its divisor at infinity, and vanishing of the first structure-sheaf cohomology of the surface. By Hodge decomposition and Gysin the character has no first cohomology on the affine surface. Connectedness excludes degree zero and affineness excludes degrees above two. Thus the degree-two character space has dimension 65.
