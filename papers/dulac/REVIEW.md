# Adversarial review of the Dulac paper

Internal historical review · [Recorded text at e59218c](https://github.com/agerko1729/o-minimality/blob/e59218c1977310c9bdafeb4676821e824a471b3b/papers/dulac/REVIEW.md) · [Review edition 1 and response](../../docs/ReviewResponse.md)

**21 December 2026 · Internal AI assessment of [the submitted version](https://github.com/agerko1729/o-minimality/tree/222ed5bd4a13b45f0dd0a6e81e2a80a47bfc39b8/papers/dulac) and its Lean proofs.**

**Recommendation on that version — revise the scope and attribution.** My strongest objections concern the quantifiers in the positive results, the account of the resolution hypothesis and the priority of the questions. I found no counterexample to the two main theorems with their stated hypotheses. Several quite modest changes to those hypotheses give false theorems. The [revised paper](https://github.com/agerko1729/o-minimality/blob/e59218c1977310c9bdafeb4676821e824a471b3b/papers/dulac/paper.pdf) makes those failures and the two constructions of the expansion explicit.

## Second reading of the manuscript

The [first revision](https://github.com/agerko1729/o-minimality/blob/fb3934c4b43d27b8d650f6bd800fc442e1f91a5b/papers/dulac/paper.pdf) still invited four wrong readings.

* **“Joint dependence is new even with the linear part fixed.”** [Kaiser, Rolin and Speissegger, §8, Proposition 8.1](https://arxiv.org/pdf/math/0612745#page=46) already treat analytic unfoldings with fixed nonresonant linear parts, common one-sided passage domains and analytic connecting maps, including the composition around a polycycle. Section 1 gives the comparison at that strength. See the quadratic saddle in [the correspondence manuscript, §9](https://github.com/agerko1729/o-minimality/blob/e59218c1977310c9bdafeb4676821e824a471b3b/papers/speissegger/speissegger-arxiv.pdf#page=32) for failure of the common-domain condition even with fixed linear parts. The calculation $\partial_\lambda x^\lambda/x^\lambda=\log x$ explains why even a linear saddle with variable ratio presents a different problem.
* **“Divergence makes this example inaccessible to previous results.”** Section 4.3 uses Euler's equation. Compare [Rolin, Sanz and Schäfke, Example 3](https://uvadoc.uva.es/bitstream/handle/10324/68189/2007_Rolin-Sanz-Schaefke_ProcLMS.pdf?sequence=1#page=7). In the sign convention here, [Speissegger's antiderivative corollary](https://arxiv.org/pdf/math/9710220#page=1) and the linear integrating factor recover the entire transition from a single primitive. The displayed formula now makes the easy case explicit. A primitive for each of infinitely many equations would not by itself give a joint graph.
* **“A component bound already implies the theorem.”** Section 2 now states up front what is missing for [Wilkie's criterion](https://ems.press/content/book-chapter-files/27125?nt=1#page=2). It locates the counting precedents in [Gabrielov, Corollary 1](https://www.math.purdue.edu/~gabriea/ProjectionsOfSemianalyticSets.pdf), [Bierstone and Milman, Theorem 3.14](https://www.numdam.org/item/PMIHES_1988__67__5_0/) and [Khovanskii, proof of Theorem 3](https://www.math.toronto.edu/~askold/1984-Faa-2-english.pdf). Section 7.2 now credits the original uniform limit-cycle result at the point of recovery.
* **“A bound is needed on every arc, and the figure illustrates the moving centre.”** The compact- and open-section examples used to interrupt the connected-target proof. The figure followed the wrong quintic. Section 7 now groups the failure cases, keeps the drawing with its equation, and labels the two directions of the leg argument. The appendix links directly to the criterion and says which quintic is formalized. Those links now point to a revision containing the cited files.

## Claims I tried to break

| Test | Outcome |
| --- | --- |
| Can each germ have its own o-minimal structure, or can one shorten the germs after seeing a formula? | Neither would prove Theorem 1.1. One must fix an expansion and radii for **all** the germs, then allow mixed formulas with arbitrary real parameters. [`physical_maps`](../../DulacOmin/Theorems.lean) has that order. Section 1 now says so explicitly. |
| Could the named “graph” be empty? | [`NamesSectors`](../../DulacOmin/Theorems.lean) alone would not rule this out. [`dulac_transition`](../../DulacOmin/Theorems.lean) constructs a map on a strictly positive interval. [`Realizes`](../../DulacOmin/EndpointsTransition.lean) identifies the actual first hit on every shorter inlet, with the outlet on the specified side. The theorem takes a sector and admissible gates. It does not construct a sector wherever one might want to place sections. |
| Does a smooth reparametrization preserve the assertion? | Already for a linear saddle one can add a flat sine perturbation to the identity and obtain infinitely many isolated fixed points. The section germs in the analytic statement must be controlled through the limiting points. See §4. |
| Does local passage persist on a rectangle of all inlets and nearby coefficients? | The relation is partial. It tests existence and the whole regular segment. Even persistence of the equilibrium is unnecessary. The [unfolding](../../DulacOmin/Unfolding.lean) tests the actual domain. The positive-time condition allows the start to be on the target, and excludes intermediate visits. No elapsed-time function is asserted. |
| Is connectedness of the return target dispensable if the number of pieces is bounded? | No. In §7 a fixed linear focus detects all radii $e^{2\pi n}$ using just two target points. With two **fixed compact transverse segments** a linear family detects exactly $\lambda=\log(2)/(2\pi n)$, $n\ge1$. The intervening orbit stays between radii 1 and 2. Splitting the target and applying the theorem twice loses precisely these cross-component passages. |
| Could the failure be an artefact of marking boundary points? | Delete the four ends. Start at radius $1-\lambda$ and finish at $2+\lambda$. On $0<\lambda<1/2$ each positive turn number gives one distinct parameter. Earlier crossings lie in the gap between the segments. This is a countably infinite slice through the joint graph with **both marks in the interiors**. |
| Can one omit simple connectedness in §8 if the domain contains no zeros? | Removing the origin from the focus plane leaves every spiral crossing in place. The index argument needs the disc bounded by the relevant Jordan curve inside the domain. In the simply connected case zeros on that compact disc are finite by isolation. |

The [new Lean examples](checks/DisconnectedReturn.lean) use [`Returns.returns`](../../DulacOmin/ReturnDefinable.lean), the predicate of the positive result. They check definability of the targets, the hit criteria, the lower bound of $1/2$ on the transverse velocity along the segments, and nondefinability of the three joint graphs in every o-minimal geometric expansion of the project. The observation about *each* neighbourhood of the centre in the closed-segment example follows from the displayed sequence in the text.

## Which neighbourhoods and sections are allowed?

[The section hypotheses](../../DulacOmin/EndpointsPairing.lean) require both sections to stay in the sector, off the bounding half-leaves, on entire short positive intervals. Transversality alone does not ensure this at the end of a bounding arc. For the linear saddle use the chart on the closed unit square

$$
H(u,v)=(u,v[1+g(uv)]),\qquad
g(t)=\tfrac14 e^{-1/t^2}\sin(1/t)\quad(t>0),\qquad g(0)=0.
$$

The chart commutes with the flow since $uv$ is constant. Its second coordinate increases strictly with $v$. Indeed for $0<t\le1$ we have $|g(t)+tg'(t)|\le1/e$, by bounding $e^{-z^2}(1+2z^2+z)/4$ for $z=1/t\ge1$. Take transverse analytic sections $i(s)=(s,1)$ and $j(t)=(1/2,t)$. For small $s>0$, the first hit in the plane is always $j(2s)$. But $i(s)$ belongs to the chart image exactly when $g(s)\ge0$. In that case the model hyperbola stays in the square until the hit. Restrict the passage to this sector and its domain has infinitely many gaps. The hypothesis on the whole inlet excludes this example. The proof in §4.4 uses the chart to find the interval. It never needs to name the sector as a definable set.

One sector also cannot replace the **whole** saddle neighbourhood in §8.2. For the field $(x^2,y^2)$ the quadrant $x>0>y$ has oriented saddle coordinates $(e^{-1/x},e^{1/y})$ extending continuously to the axes. Under the point blow-up $(u,v)\mapsto(u,uv)$, division of the lifted field by $u$ gives $(u,v(v-1))$. There is a source at $(0,1)$. The exclusion of sources in the proof uses the full saddle neighbourhood. In [the later Lean proof](../speissegger/formal/AnalyticSaddle.lean), an orbital chart controls local leaves and a separate sector supplies the gates. The elementary and later analytic proofs require transversality only at the outlet. The original resolution proof and the manuscript assume it at both ends.

## When does a disconnected target actually fail?

**It is the uniform assertion that fails.** It would be wrong to infer from the two-segment example that a disconnected target can defeat definability for a single fixed field and fixed target. The new Proposition 7.4 proves the opposite. For each pair of distinct components, take any one reference return $K$ between them if one exists. Moving the time origin to a common interior point of two returns forces both directed segments to be identical. Otherwise one of the four ends is in the other's open part. All the other returns between those components therefore survive when $K$ is added to the target and removed from the allowed interior. The reference itself can be tested separately, even when it is inadmissible for every interior under consideration. Extra visits to **any** component of the original target are still forbidden.

The [closed Lean theorem for fixed field and target](checks/DisconnectedReturn/Fixed.lean) allows an arbitrary definable family of interiors. For a family of fields and targets, the [criterion](checks/DisconnectedReturn/References.lean) proves the equivalence in the formal expansion. A uniform bound on the number of legs with one nonvanishing velocity component is needed for only **one** reference per pair in each fibre. Bound the size of this existential search and the connected-target theorem gives **all** marked returns. Conversely, the marks parametrize each returning trace as a definable set. Uniform finiteness for its intersection with the first velocity zero set then bounds the subdivisions of every return between different components.

Fixing the outlet alone does not suffice for first hits. For the fixed expanding linear focus the singleton $(1,0)$ admits no returns. The inlet radii whose trajectories hit it are $e^{-2\pi n}$, $n\ge1$. Earlier crossings of that inlet are permitted for such a first hit. This is why adding the entire inlet to the target would change the problem.

There is a trap even with two fixed points. In the [quintic example](checks/DisconnectedReturn/Marks.lean) at the end of §7 the angular velocities on the inner and outer parts cancel. The unmarked return agrees with the constant ordered pair $P=(1,0)$ to $Q=(2,0)$ for all positive parameters. Membership of a single intermediate point detects the parameters $1/(2\pi n)$, $n\ge1$. Merely checking unrestricted endpoint graphs would miss this failure. Deleting the point from the allowed set recovers it. The [converse argument](checks/DisconnectedReturn/Interiors.lean) quantifies the deleted point as an extra parameter.

**Can we check every fixed puncture separately?** No, even with the same fixed target $\{P,Q\}$ and every individual test semialgebraic. The second quintic in §7 moves the center to $C=(1-\lambda,0)$ for $0<\lambda\le1$. Put $s=|Z-C|^2$, $a=|P-C|^2$ and $b=|Q-C|^2$. Two checks on the trajectory are

$$
t(s)=\frac{a^{-2}-s^{-2}}4,\qquad
2s^3\frac{d}{ds}\left(1-\frac{a+b}s+\frac{ab}{s^2}\right)
=2((a+b)s-2ab).
$$

The first shows that the passage takes finite positive time, although the time is unbounded in the family. The second gives the lifted angle $\theta(s)$ with zero value at both ends. The exceptional set for a fixed $Z\ne P,Q$ is given by $a<s<b$ and $Z-C=\sqrt{s}(\cos\theta,\sin\theta)$. Here $|Z-P|\le\sqrt{s}+\lambda\le2\sqrt{s}$ and $|\theta|=(1-a/s)(b/s-1)\le16/|Z-P|^2$. This is a globally subanalytic subset of the **parameter line**, hence a finite union of points and intervals. At the moving point $Z=P+((\sqrt{2}-1)\lambda,0)$ we have $\theta(2a)=(2-b/a)/4$. The interior contains the point precisely for $\lambda=(\sqrt{2+8\pi n}-1)^{-1}$ with $n\ge1$. So the joint unmarked puncture test fails even with a linear choice of puncture.

How many parameters can a single puncture exclude? Take $Z=P+(h,0)$, $0<h<1$. Then

$$
|\theta((h+\lambda)^2)|
=\frac{h(1-h)(h+2\lambda)(1+h+2\lambda)}{(h+\lambda)^4}.
$$

This decreases strictly in $\lambda$. Its logarithmic derivative is $2/(h+2\lambda)+2/(1+h+2\lambda)-4/(h+\lambda)<0$. Its limit at zero is $h^{-2}-1$ and its value at one is less than $3$. Thus exactly $\lceil(h^{-2}-1)/(2\pi)\rceil-1$ parameters are excluded. The ceiling and subtraction account for the missing endpoint $\lambda=0$. This gives a second proof of failure by uniform finiteness.

**Can the entire trace collapse to a point?** Dilate the first quintic instead. For $0<\lambda\le1$ the target is $\{(\lambda,0),(2\lambda,0)\}$. In physical coordinates put $s=x^2+y^2$. The field is

$$
 \lambda^5(x,y)+s(2s-5\lambda^2)(-y,x).
$$

Dividing space by $\lambda$ and multiplying elapsed time by $\lambda^4$ recovers the original trajectories. The origin is never on the trace. Any other fixed point $Z$ is missed for $\lambda<|Z|/2$. For $\lambda\ge|Z|/2$ the absolute lifted angle is at most $9/(4|Z|)$. Restricted trigonometric functions therefore define the puncture test separately for each $Z$. The joint test fails already along the semialgebraic choice $Z=(\sqrt2\lambda,0)$. Both variants have bounded polynomial coefficients and bounded traces. They are written arguments outside Lean.

## Checks on the proof

- **Isolated zeros and projections (§2).** Counting regular zeros would not by itself justify an o-minimal expansion. Check the intervening bound on connected components of fibres, total smooth pullbacks on the enlarged domain and [Wilkie’s quantifier-free criterion, p. 634](https://ems.press/content/book-chapter-files/27125?nt=1). A zero extension of an arbitrary restricted function need not be smooth at the edge. The proof names smooth functions first and recovers the restricted graphs by domain tests. The [Hilbert16 passage input](https://github.com/agerko1729/hilbert-16-uniform/tree/b415e7ba0ec3fc30b65fb2a4bc1564c7a0f9f2b2) gives both endpoint orders with a fixed tuple of auxiliary parameters on a region. The final cycle theorem is unnecessary.
- **Orientation and the residue (§§3–4).** Time reversal transposes the relation. The positive analytic unit used in preparation preserves its orientation. On a saddle-node side the primitive is $X^{-k}+c\log X$ modulo an analytic function. For $q=b^{-k}$ and $V=h^{-k}$ the corrected endpoint is $V-(c/k)\log(V/q)$. The sign of the reciprocal clock is $-s$. For the linear vertical equation in §4.3 the exact multiplier in **either** clock direction is $e^{q-V}(b/h)^c$. Omitting the residue loses a possibly unbounded factor. A second example has factorially divergent weak separatrix.
- **Uniformity (§§5–7).** Arbitrarily many small pieces per trajectory would not give a first-order formula. The argument uses uniform finiteness for the cuts and bounds intersections by planar separation. For extra labels on the target and the allowed region use [`Common.firstReturns`](../../DulacOmin/Common.lean). The shorter [`first_returns`](../../DulacOmin/Theorems.lean) is indexed just by the polynomial coefficient space. The displayed subdivision counts in the paper are estimates in the written argument.
- **Analytic topological saddles (§8.2).** The original [resolution proof](../../DulacOmin/ResolutionSector.lean) takes a proper local resolution as input. The later [`AnalyticChartClaims`](../speissegger/formal/SaddleCheck.lean) proof uses a globally subanalytic restriction of the field and bounded crossings. Its remaining orbital chart assumption controls which points map to the same saddle leaf. This second proof is in the expansion built from the Hilbert16 analytic functions. Equality of its definable sets with those of the endpoint expansion remains open.

## Do the two constructions define the same sets?

We can prove **one inclusion for compatible choices**. Appendix A.1 matches the equations, including the rescaling at the upper end of a reversed additive root. [Definition 4.6 and Theorem 10.3](https://github.com/agerko1729/hilbert-16-uniform/blob/b415e7ba0ec3fc30b65fb2a4bc1564c7a0f9f2b2/paper/H16-journal-article.pdf) allow the smaller domains. The [charts](../../DulacOmin/EndpointsDomains.lean) and [supply of definable atoms](../../DulacOmin/EndpointsSupply.lean) let us name each corresponding total pullback in the formal expansion. The written comparison gives no converse.

Two tempting shortcuts fail.

* A test on every derivative need not tell us anything about the domain. The zero function on infinitely many disjoint open intervals accumulating at zero passes every [channel test](https://github.com/agerko1729/hilbert-16-uniform/blob/b415e7ba0ec3fc30b65fb2a4bc1564c7a0f9f2b2/Hilbert16/Insertion/Channels.lean#L53). Its restricted graph is **not** definable in any o-minimal structure.
* Analytic continuation in a bounded parameter need not preserve definability over an unbounded clock. For an example using [Kneser's tetration](https://github.com/agerko1729/o-minimality/blob/e59218c1977310c9bdafeb4676821e824a471b3b/papers/kneser/paper.pdf), take $|a|<2$, $t>0$ and put $u=t/(1+(a-1)^2t^2)$. The function $1/(1+T_K(u))$ is bounded and analytic through each finite boundary point. On $|a|<1/2$ we have $u\le 1/(2|a-1|)\le1$, so restricted analytic functions suffice. At $a=1$ it recovers $T_K(t)$, which eventually exceeds every fixed exponential iterate and hence is not definable in $\mathbb R_{\mathrm{an},\exp}$. The larger strip still has a definable graph in an o-minimal expansion by the tetration theorem. This example concerns the argument by continuation. It makes no assertion about extending any of the five endpoint models.

## Priority and remaining risk

The earlier record includes [Kaiser, Rolin and Speissegger, pp. 2–5](https://arxiv.org/pdf/math/0612745#page=2) and [Speissegger’s 2010 slides 7–8](https://gtm.imj-prg.fr/Speissegger-10.pdf#page=7). The introduction retains the attribution to Dmitry Novikov as motivation. It makes no claim of priority for a private communication. The separate question about the Pfaffian closure of the specific nonresonant structure remains open here. [Mourtada and Moussu](https://www.numdam.org/item/BSMF_1997__125_1_1_0.pdf#page=2) study 1-Pfaffianity for reduced equations. [Speissegger’s Pfaffian closure theorem](https://doi.org/10.1515/crll.1999.508.189) treats individual Rolle leaves. Neither assertion by itself gives the joint coefficient graph.

[Dulac’s §17, equation (60)](https://www.numdam.org/item/MSM_1934__61__1_0.pdf#page=36) already allows an additive term when the formal weak curve diverges. See also [Mattei and Moussu, Appendix II, Theorems 1–2](https://www.numdam.org/item/10.24033/asens.1393.pdf#page=54) for both analytic preparations. The polycycle corollary now credits [Ilyashenko](https://doi.org/10.1070/RM1985v040n06ABEH003701) and [Écalle](https://www.imo.universite-paris-saclay.fr/~jean.ecalle/ecadulac.html). It assumes the stated factorization. Compare the no-recrossing argument in §8.1 with [Moussu and Roche, Proposition 4](https://www.numdam.org/item/10.5802/aif.1297.pdf#page=11). Their hypothesis is simple connectedness **after** removing the singular set. Even a single saddle here punctures a disc. The turning argument accounts for the missing points by their indices.

The [project credits](../../CREDITS.md) identify the adaptation of Kirov’s Jordan curve theorem and distinguish the actual Abel code revision from the [updated attribution to Chernikov, Kaplan and Padgett](https://github.com/archernikov/abel-formalization/blob/8edcec87696bda6a7253221a3007da97d1db4b65/README.md). The complement theorem itself is Wilkie’s.

The [older review](../../docs/Review.md) and [original verification](../../docs/Verification.md) concern a fixed earlier edition. See the [new checks](../../docs/AdversarialReview.md) for the revised manuscript. The checks leave the translation between formal hypotheses and conventional geometric language to the reader. In particular, a proof in the second expansion cannot certify every substitution and numerical count in the first proof. Independent human review is pending.
