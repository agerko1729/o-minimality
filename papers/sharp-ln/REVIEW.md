# Adversarial review of the LN manuscript

[Version reviewed](https://github.com/agerko1729/o-minimality/tree/222ed5bd4a13b45f0dd0a6e81e2a80a47bfc39b8/papers/sharp-ln) · [Revised paper](paper.pdf) · [Source](paper.tex) · [Verification of this revision](../../docs/AdversarialReview.md) · [Run the examples](README.md#rebuild-and-run-the-examples)

**Revised 21 December 2026.** This internal, AI-assisted review supersedes the 18 December verdict on formal verification. Both main conclusions now have Lean proofs on the readings in §12. The paper's proofs and its comparison to the sources still await independent peer review.

## Findings that change how to use the results

1. **The cost claim has a real obstruction.** In §11.6 the interval of definition, the attained image and the restriction interval are fixed. The local rule even has a uniquely determined analytic continuation. Yet the solution graph intersects the diagonal in $2n-1$ points, and the full rule takes the value $1$ at $2n$ points. A degree-one test and projection suffice in each case. Thus *both* full graphs escape every fixed pair in any one sharp filtration as $n$ grows. We added the independent level count and its exact rational checks. It would be false to advertise degree-one costs in an arbitrary reading of (147).
2. **The previous summary of the relative theorem was too broad.** [`relative_extension`](../../SharpPfaffian/Pfaffian/Main.lean) takes [`Extension.Sharp`](../../SharpPfaffian/Extension/Sharp.lean), which includes an effective cylindrical decomposition bound and reserves degree zero for the empty and full sets. Normalizing degree zero leaves every positive charge intact (§10.2). The written Theorem 10.1 starts from the sharp operations and an effective unary component bound. One can first apply the effective fixed-base reduction in §9.3 once. It supplies the missing cells while retaining positive charges. The sum of the input degrees plus one still covers every individual degree, including those raised from zero. This preliminary step has no direct counterpart in the cited Lean theorem type. The [LN base](../../SharpPfaffian/Extension/LNBase.lean) meets the stronger hypothesis, so this mismatch does not propagate to either main theorem.
3. **The original family statement did not cover a mixed chain.** [`Presented`](../../SharpPfaffian/Geometry/Families.lean) permits either kind of system for each graph. That cannot by itself justify the disjunction at *each row* in Proposition 11.1. [`Mixed.Rows`](checks/MixedRows.lean) puts the disjunction inside the quantifier over the states. The supplement gives both the cost at the chain-length stage and the simultaneous extension. Its ordinary step reads only earlier coordinates and the current scalar variable. Its analytic step uses the original branch preparation. Neither treats the later solutions as available predicates.
4. **Lean and the manuscript establish several conclusions by different arguments.** The old manuscript and review gave obsolete or contradictory descriptions of their status. Section 12 now identifies the closed theorems and where the correspondence stops. Section 3 includes a construction of the semialgebraic support by tangency, as in Lean, alongside the alternative using a trajectory estimate. Section 4 gives the local degree argument for the specific multiplicity being counted. Section 7 gives a connected null-set example showing why controlling the number of components alone fails under limits.

## Verdict on scope

**Theorem 1.2 stands on a separate argument.** The bounds for the unrestricted exponential over the LN base do not depend on (147)–(148). Sections 2–5 give the analytic estimates. Sections 6–9 and 11.1 turn them into sharp bounds on the original LN graphs. Section 1.2 then uses $f'=f$ and the same graph criterion. It needs neither the scalar iteration of §10 nor the branch selection of §11.3. [`sharp_ln_exp_original`](../../SharpLN/MainTheorem.lean) concludes a [single filtration](../../SharpLN/SharpStatement.lean) with the claimed charges, exhaustiveness, operations and cells. The [decomposition](../../SharpLN/Cells.lean) covers the whole space and checks equal or disjoint projections at every level.

**[Conjecture 4](https://arxiv.org/pdf/2405.16963v1#page=8) asks for a sharp filtration.** The [printed definition](https://arxiv.org/pdf/2405.16963v1#page=34) displays prefixes in (146), describes coefficients on the full image and leaves the restriction domain in (147) unspecified. [`Witness.supported`](../../SharpPfaffian/Pfaffian/Witness.lean) requires LN-definable partial maps on the prefixes and an LN-definable output map. Analyticity is imposed on the chain and the composite output. [`all_choices`](../../SharpPfaffian/Pfaffian/Original.lean) retains all LN graphs and also covers families requiring analytic maps. Section 11.5 shows why mere factorization *on the image* of a coupled system can admit global sine. The printed wording alone does not determine which of these interpretations was intended.

**Assigning costs from (147)–(148) is a further claim.** Fix one family of presentations and one primitive-recursive bound for the family. The direct route needs controlled descriptions of the domain, rules on attained prefixes and output. A second route uses counted analytic extensions on open sets about the full solution graph, locally independent of later states. It constructs rules in earlier scalar extensions. It need not produce prefix rules in the original base. A bound for (147) alone cannot use an image description paid for only in (148).

The common bound is [`Tower.Bounded`](../../SharpPfaffian/Tower/Assignment.lean). Moving the existential quantifier on the bound *inside* the family would make every individually described graph eligible. The counterexample above excludes that conclusion. The polynomial-wall example in §11.3 separately shows that domain costs cannot be dropped. A horizontal slice has $m+1$ components even for a constant chain.

## Where a refutation would matter most

| Place | Failure tested | Safeguard in the argument |
| --- | --- | --- |
| Lemma 2.1 and Theorem 3.1 | Tiny nonzero Jacobians, dropped ranks or fields commuting only along the solution could defeat a uniform fiber bound. | A separate projection direction is chosen on each face. Flags through rank-deficient faces survive. In the new construction all fields are tangent on the retained pieces. The closure covers the solution graph, even on box faces. All trajectory derivatives of each bracket vanish there. |
| Theorem 4.1 | One chart per radial scale grows with the modulus. Omitting an inner lateral boundary can lose a zero. | Area in the coordinates $(z_j,a_j/z_j)$ controls both ends. The proof groups strips by area, excludes every lateral wall and counts the remaining windings. Each recursive call lowers $(n+1)2^s$. |
| Theorem 5.1 and §11.1 | Tiny variable radii or a small extension parameter could introduce uncharged reciprocals. | The unscaled radii stay ordered on the extended base. Product charts use integral exponents and pull back the extended radii. Compensating scalar factors enter polynomial tests. |
| Theorems 6.1 and 6.4, §§7–9 | A singular rule can destroy clean intersection. A compact limit can lose definability. A long list of heights could increase format. | The direct argument uses locally Lipschitz rules. Compact limits first give topological partitions. After ordinary o-minimality is established, §9.3 constructs definable cells and compares inputs in pairs. Individual cell degree is independent of the number of inputs. |
| Theorem 10.1 and Lemma 10.2 | Recursion with a varying number of stages need not preserve primitive recursiveness. | The preceding component exponent never sets a queried format. The format majorant is iterated first. The exponent bounds are then evaluated in reverse order. Section 10.1 recovers singular scalar values by component selection and closure. |
| Proposition 11.1 | Projecting a full graph can give both square roots. Definable choice can select the wrong one. | Freeze the input and earlier states. Analytic continuation in the single current state gives uniqueness on each fiber component. Incidences and continuity identify a constant component label over each connected base cell, without using later graphs as predicates. |

The slit-plane example in §11.3 breaks continuation with only finite smoothness. In §11.6 the domain and image of the solution and the restriction domain are all fixed. The example still produces $2n-1$ intersections at bounded local rule cost. This refutes that cost convention. Section 11.1 also gives a diagonal in four variables that cannot be generated from the printed LN atoms by (7) alone. It compares finite derivations and specifies an exhaustive syntax with permutations.

Three consequences are easy to misread.

* [Binyamini, (18) and Lemma 9](https://arxiv.org/pdf/2405.16963v1#page=10) compare the cell with its extension. At length one with the literal integer ceilings that inequality fails. For the annulus of radii $11/10,3/2$ and $\delta=9/10$ the two costs are $6$ and $5$. The [rational check](checks/check_boundaries.py) tests both the strict enlargement and the decrease. Section 5 now gives the example and a separate recursive comparison if the $n$ in (19) excludes point coordinates. The smaller charges can be used in the written argument. The Lean definition counts points.
* An arbitrary Pfaffian subfamily can be empty. Exponentiation on the whole line cannot be an atom in that reduct. Section 11.2 now specifies when the exponential and the unrestricted coordinate copying graphs are available.
* The conclusion is effective in the sense of primitive-recursive existence. Evaluating the recursions of §§4, 5 and 10 at a numerical input would require choices of the semialgebraic decomposition and formula-size majorants. The Lean predicates do not give executable code to decompose arbitrary real inputs.

## Four attempts to break the analytic proof

The first two apply equally to Lemma 5.1 of the [period manuscript](../sharp-periods/paper.tex). The last two test features of LN Theorem 4.1 that change when one works on polydiscs as in period Theorem 7.1. These calculations test the written proofs. They do not follow from the kernel checks.

### 1. Can a connected piece have arbitrarily large incidence on one face?

Yes. In $\mathbb C^2$ take the surface $\sigma$ parametrized by $(z,w)=(p^m,rp)$ with $p=e^{i\theta}$, $0<r<1$, and integer $m\ge1$. Its description uses $|z|=1$, $0<|w|<1$ and $\bar z w^m$ real and strictly positive. The polynomial degrees are at most $m+1$. The parametrization is one-to-one in the interior and extends smoothly over the closed cylinder. With orientation $d\theta\wedge dr$ the induced direction at $r=0$ is increasing $\theta$. Stokes on the cylinder thus gives coefficient $+m$ on every counterclockwise arc of the circle $w=0$. Fixing $z=1$ and $|w|^2$ near that circle picks out all $m$ sheets.

Take $H(z,w)=(1-|w|^2)z$, $L=A=I$ and $B=dH$. In the chosen coordinates the determinant is $2mr(1-r^2)>0$. Every point of the punctured unit disc has exactly $m$ preimages. In particular the large coefficient occurs under the fiber lemma's hypotheses. [Hardt, Lambrechts, Turchin and Volić, Proposition 3.4 and Corollary 3.7](https://arxiv.org/pdf/0806.0476#page=11) justify using integer chains on the source. The extra bound in §2.1 comes from testing the boundary against a bump on a face and a cutoff in squared transverse distance. Fixing the tangential coordinates turns the latter level into a single quadratic. Counting regular points on these slices is essential.

### 2. Can all flags through a collapsed face be discarded?

No. For $g(x,y)=(x,xy)$ on the open unit square, the left edge $e$ maps to the origin. Its induced orientation is downward, so its endpoint signs are $+1$ at the bottom and $-1$ at the top. In the palettes of §2.2 the edge slopes are $0,1/4$ and the vertex slopes are $0,1/6,1/3$. Take the horizontal ray on $e$, and slopes $1/6,1/3$ at its bottom and top. Each chosen vertex ray clears *both* edge lines. The distance for slopes $a,b$ is $|a-b|/\sqrt{(1+a^2)(1+b^2)}$, greater than $1/24$ here since the gaps are at least $1/12$. The required threshold is only $c_2=1/96$.

The one-ray current on $e$ vanishes. The determinant with the edge ray first and either vertex ray second is positive. The two weighted densities are therefore $+1$ between slopes $0$ and $1/6$ and $-1$ between slopes $0$ and $1/3$, in the right half-plane. Omitting them leaves a spurious $+1$ on the intervening sector even far outside the image of the square. The proof sums over **all** flags before bounding terms. In a length-$j$ product the face $t_j=0$ has sign $(-1)^j$ and the last-factor boundary in the shorter product has sign $(-1)^{j-1}$. For $i<j$, omitting $t_i$ leaves a map independent of the intermediate face. The sum of the corresponding two-step incidences vanishes by $\partial^2=0$. This uses the same ray for a given face in every flag. Every ray has first component greater than $1/2$, so a single truncation parameter suffices to make the primitive vanish on every far face.

The repository's [original square check](checks/check_boundaries.py) used different slopes. The new test in the same script uses the directions above, verifies the distance inequalities by squaring, and tests the signed identity off the walls using rational arithmetic. Deleting the left edge and its flags breaks the identity at 173 of the 2,754 tested points, including 148 with first coordinate greater than one.

An independent proof checks the sign and the dependence on the direction. [Hardt, Lambrechts, Turchin and Volić, Proposition 3.4](https://arxiv.org/pdf/0806.0476#page=11) permit a singular closure compact in the ambient set. Their [Corollary 3.7 and Proposition 3.8](https://arxiv.org/pdf/0806.0476#page=14) give the boundary and product rules for the source chains. Write $C_\sigma=g_*[\sigma]$. For a current $U$ supported in $x_1\ge c$, push the product of the positive ray with $U$ forward by $(t,x)\mapsto x+tv$, ray first, and call the result $R_vU$. The support maps properly because $v_1>1/2$. Stokes gives $\partial R_vU=-U-R_v\partial U$. Starting with the vertices, define

$$
U_\sigma=C_\sigma+\sum_\tau a_{\sigma\tau}R_{v_\tau}U_\tau .
$$

Induction gives

$$
\partial U_\sigma=\sum_\tau a_{\sigma\tau}(C_\tau-U_\tau)
=-\sum_\nu\left(\sum_\tau a_{\sigma\tau}a_{\tau\nu}\right)
R_{v_\nu}U_\nu=0 .
$$

Expansion gives exactly the flag sum. The top current $U_S$ on $\mathbb R^k$ is constant as a distribution since it is closed, and it vanishes sufficiently far to the left. This proves the identity. Even if $C_\tau=0$, $U_\tau$ can be nonzero. The annulus in §2.1 also exhibits an inner circle of incidence $-m$ for any $m\ge3$. A sign alone does not represent such an incidence.

### 3. Can perturbation preserve multiplicity inside the counting product?

It need not. Take $a_1=1$ and $F(y,z)=((y-1)^2-z^3,z)$, with $z$ ordinary. The first row cuts out a cusp at $(1,0)$. The second forces $z=0$, leaving a double root in $y$. The target $(t^2,0)$ smooths the first level and gives two roots $(1\pm t,0)$ with determinants $\pm2t$. For $0<t<b/(1+b)$ both leave the counting circle $|y|=1$, but both lie in $P_{1+b}$. Their **real** Jacobians are both $4t^2$. This is why degree in an ambient ball, simultaneous regularity of the first rows and of the full tuple, and the enlarged counting product occur together. The period proof uses the same degree argument on faces of the closed polydisc. [Khovanskii, §5.2, Theorems 1 and 2](https://www.math.toronto.edu/askold/1982%20Arnold%20Vol%201%20english.pdf#page=3) identify the local mapping degree with the dimension of the local algebra at an isolated zero of a square holomorphic system. The Lean multiplicity statement uses nearby regular fibers. The comparison to the algebraic length is external.

### 4. Can one omit just one reciprocal coordinate?

Take $a_y=t^4$, $a_z=t^2$ and the degree-one tests $z-y$ and $G-1/2$, with $G=t^2/z$. On $P_2$, $|G|<2$ and its Euler derivatives are $0$ and $-G$. The data stay bounded as $t\to0^+$. Write $R=1+6b$. In $U=P_R$ the diagonal over $t^3<|y|<t$ actually starts at $|y|=t^2/R$ for small $t$. There is no loop at the proposed inner cut $t^3$. The simple zero $y=z=2t^2$ lies in $K_1$. The outer loop has winding zero since $G$ there has modulus $t<1/2$.

In the coordinates $(y,z,t^4/y)$ alone, the area of the band is

$$
2\pi(t^2-t^4/R^2)+\pi(R^2t^4-t^6).
$$

Both this area and the outer length tend to zero. The curve escapes at $|z|=t^2/R$, so treating the outer loop as its entire boundary would miss the root. The omitted coordinate $w_z=t^2/z$ contributes $\pi(R^2-t^2)$ by mapping the band once onto $t<|w_z|<R$. The actual metric therefore keeps this band out of the small-area case. Truncating at $|w_z|=R_z$ with $1<R_z<R$ exposes a clockwise inner loop in $y$ on which $G-1/2$ winds once **positively**.

For a genuine small-area group the revised §4.3 uses a second coarea estimate. Fix a lateral coordinate, **including each reciprocal**. Excluding the moduli it attains on the cuts costs at most $2L$, regardless of the number of loops. In the open band the radii for which the entire level has length at least $b$ cost at most $2\epsilon/b$. Take $\epsilon=b^2/(256q)$. The excluded share of the $b$-wide interval is at most $\sqrt{2\pi}/4+1/(128q)<1$. Pick a remaining regular radius. Any component meeting the region of interest stays in the ambient product by its diameter bound and cannot accumulate on a cut. It is compact. The holomorphic coordinate must cover the whole circle there, contradicting the same diameter bound. The circle argument has a counterpart in [the original Lean proof](../../SharpLN/LateralEscape.lean), which uses planar measures. The previous proof on paper used area monotonicity, then one sample per relevant cut loop. Its smaller threshold wasted three powers of $q$.

LN §4.3 and period §7 now state the signed argument principle. On the compact surface, the sum of the induced phase degrees counts the translated simple zeros. The preimages of either of two opposite regular phases suffice to dominate the absolute degree on each loop. The equation using the imaginary part includes both phases, so both must be regular for the Jacobian argument. In the polydisc proof the infinite tail includes $y=0$ and needs only an outer cut. Holomorphy on the filled disc excludes the missing-wall example there.

The revised count has $M\le H_0 q^2$ large strips and at most $2M+1$ groups. This gives at most $5M+2$ individual strips and $4M+2$ cuts. LN adds one possible partial strip. With $q=(d+2)^e$ the two induction calls cost at most $H_0(d+2)^{2e}$ each. The LN count is thus at most $14H_0^2(d+2)^{4e}$ and the period count at most $13K_0^2(d+2)^{4e}$ in the notation of that article. The improvements from $7e$ apply to the **written induction step**. They give no small numerical value for the full sharpness exponents.

The existing [inner-wall check](checks/test_metric.py) uses the same band with last test $1-2G$. Multiplication by $-2$ preserves zeros and winding. The check gives rational area bounds for $0<t\le10^{-9}$ and evaluates the oriented counts at six choices of $t$ and wall radius.

## Does a sharp base keep its filtration?

The claim for positive costs is inclusion, $\Phi_{F,D}\subseteq\Omega_{F,D}$ for $D>0$. The new cells have costs in $\Omega$. Section 9.3 gives a strict example on the real field without adjoining any functions. Besides polynomial zero sets, use the single predicate $B=[3/4,5/6]$ at $(1,1)$. In the filtration generated by the sharp rules, a format-one unary expression has no projections, so off $B$ it defines a finite or cofinite set. Arbitrary translates of this generator have no special status. The new presentation leaves admit $[1,2]$ at $(1,2)$ because $h([1,2])=B$. This refutes equality of the levels under this construction. Sharp decomposition permits a larger output format, so this example gives no failure of sharp decomposition in the original filtration.

### What already follows for a fixed base?

[Binyamini, Novikov and Zak, Theorems 1.14 and 1.16](https://arxiv.org/pdf/2209.10972#page=6) bound component counts in all dimensions and give a reduction to a sharp filtration with sharp cell decomposition. [Proposition 1.38 and §1.8](https://arxiv.org/pdf/2209.10972#page=12) give the criterion for decomposition in the original sharp filtration and assert effectivity of the reductions. Controlling the number of connected components does not by itself assign costs to the components. The use of at most two sections per cell to make its cost independent of the number of inputs also has a direct precedent in [Binyamini and Vorobjov, proof of Proposition 19](https://arxiv.org/pdf/2004.06411#page=10).

One-way retention of positive costs after an effective reduction is elementary. Here is the check, related to [Lemma 5.9](https://arxiv.org/pdf/2209.10972#page=22). Suppose the reduction sends $\Phi_{F,D}$ into $\Psi_{a(F),(D+2)^{p(F)}}$, with $a,p$ monotone primitive-recursive nonnegative integers and $\Psi$ sharp with effective sharp decomposition. For $D>0$, use as a new level the sets of arity at most $F$ in

$$
\Psi_{F+a(F),\,Q_F(D)}, \qquad Q_F(D)=D(D+2)^{p(F)}.
$$

It contains both old positive levels at $(F,D)$. Cylinders have room because the queried format increases by at least one. Complement and last-coordinate projection stay at the same pair. For a finite union or intersection with $F=\max F_i$ and $D=\sum D_i$, the sum of queried degrees is at most $\sum D_i(D+2)^{p(F)}=Q_F(D)$, however many inputs there are. At degree zero keep only empty and full sets of allowed arity, so such operands simplify away or determine the result. Constant polynomial equations and the sharp rules still hold. Substituting the new indices in the bounds for $\Psi$ gives the required polynomials. The output cells inherit their positive costs in $\Psi$, using degree one if necessary. Thus this retention by itself should not receive credit as a new decomposition theorem.

### Can the component polynomial have small degree?

In the polynomial expression filtration alone the **optimal degree is $2^{F-1}$**. This is a calibration of the operation rules in §9.4. The upper bound uses [McCallum, Parusiński and Păunescu, Proposition 3.4 and Theorem 5.1](https://arxiv.org/pdf/1607.00264#page=11). The lower bound uses repeated squaring under projection, a variant of [Davenport and Heintz’s iteration argument](https://doi.org/10.1016/S0747-7171%2888%2980004-X). It applies in every sharp filtration. This is a written argument outside Lean.

- No arity bound on the expression tree alone would justify using one cylindrical decomposition. A cylinder viewed from the root removes an active coordinate. Keep its slot in the prefix and count every projection from the root, even below a cylinder. A path beginning at a unary root has at most $F-1$ projections. Thus one ordering and $F$ slots suffice for all the branches at once.
- Simply discarding a polynomial when it vanishes on a whole fiber would destroy the induction. Take $P=xz(z-y)$, with $z$ last. For $Q=x(z-y)$ the projected polynomials are $x,-xy,1$. They have constant signs on $x=0$. Yet evaluating $P$ there by removing the common vanishing factor leaves $z(z-y)$, whose two roots merge at $y=0$. The Lazard valuation of $-xy$ changes at that point. This explains why the proof keeps factors independent of $z$ and preserves valuations on the lower-dimensional cells.
- No cell in the decomposition needs an assigned expression cost to prove this unary bound. With added analytic graphs the **upper bound** has no justification by this polynomial argument. In the optional reindexing just described, even the unary sets can originate at format $F+a(F)$. The component polynomial must have degree at least $(1+p(F))\,2^{F+a(F)-1}$. See also the [period example](../sharp-periods/REVIEW.md#what-is-the-price-of-the-smaller-degree).

### Where could a variable number of stages break the bound?

The reduction for a fixed base does not specify the uniform format queries needed by Lemma 10.2. The table traces the queries in the written proof.

| Construction | What could increase format? | What actually enters the next format? |
| --- | --- | --- |
| Prefix descent, §6.4 | Encoding an entire finite set by a tuple of its points. | At prefix zero one projects a finite piece at $(K,D')$ to each coordinate with cost at most $(K+1,D'+1)$. The returned bounds multiply to bound a count. Smooth pieces are defined by fixed rank and regularity tests. The depth uses the initial dimension and row count. |
| Compact limits and partitions, §§7–8 | Putting all projected components or all sheets of a varying sequence in one product. | Terms are selected separately. Intersections need pairs. Subsequence and exhaustion indices affect neither cost. Two successive base partitions and a parallel descent have at most $(3^{n+1}-1)/2$ serial induction nodes. |
| Definable cells, §9.3 | Paying for all $N$ sets whenever one wall is described. | Each base test uses at most two inputs. A sheet is one component of a restriction involving one input and one base cell. At final refinement, each projection is a separate input. Only the list count uses $N$. |
| Union of stages, §10.2 | Setting the stage index from a degree or a previous exponent. | For a common pair $(F,D)$, use $s=\max(1,F,s_0(F))$. Stage leaves pay their index in format. After simplification, at most $D$ positive leaves and $F$ cylinders per path give degree at most $D(D+2)^{v(F)}$ for **each** expression. |

The decisive point is that the old numerical component bound is queried only on the unary projections above. Its exponent enters sums and products of exponent bounds. The stage format bound $U$ and the coefficient bound $C$ can be chosen before making those queries. Put $F_i=U^{\circ i}(F)$ and $H=\max(1,C(F_j))$. The new explicit estimate $(2+e_0(F_j))^{(2H)^j}$ in §10.2 bounds the component, cell count and individual degree exponents at stage $j\ge1$. It follows by applying $2+V(F_i,b)\le(2+b)^{2H}$ on return from each step. This is primitive recursive jointly in $F,j$. The argument gives no procedure for choosing components of arbitrary definable sets or subsequences. As noted above, the written argument from the unary bound goes beyond the arbitrary-base Lean theorem's hypotheses.

## Does the full Pfaffian closure have sharp costs?

The initial manuscript left out a consequence of its uniform iteration argument. [Jones and Speissegger, Theorem 1](https://math.hawaii.edu/home/jla/140-431-1-PB.pdf#page=2) identify the definable sets of the Pfaffian closure with the union of the **iterated** expansions by total scalar solutions with total $C^1$ rules. Take just those solutions in Lemma 10.2. At format $F$ use stage $\max(1,F)$. Every finite formula occurs eventually, and every positive cost remains available at later stages. The stage bounds are primitive recursive jointly in stage and format. This proves effective sharpness with sharp cell decomposition. It neither identifies a single analytic extension with the full closure nor charges a leaf from its defining distribution.

The **additional assertion** of Corollary 10.3 uses a different iteration. The earlier quantitative results include [Fratarcangeli, Theorem 1.8](https://www.impan.pl/shop/publication/transaction/download/product/88683#page=4) on uniform component counts and [Fornasiero and Servi, §6](https://doi.org/10.1215/ijm/1369841803) on recursive topological bounds. The costs here use two indices and a sharp base. In one filtration on the closure, if the open domain and hyperplane incidence each cost $(F,D)$ with $D\ge1$, every individual Rolle leaf costs $(F+1,D)$. Here are the points most likely to break this argument.

* **A transverse coordinate can change repeatedly.** No partition by the leaf or cover of it by global graphs is used. The orthogonal projector onto the normal line is definable from incidence by one formula with $O(n^2)$ variables. The rank tests are made on base pieces. At a leaf point one nonzero row gives the graph slope locally and uniqueness along the flows. The dimension drops by at most one per *factor*, regardless of the number of rows of the projector.
* **A witness to two crossings can leave the base language.** The earlier factors already impose other leaves. The projected arc could even be a loop. [Speissegger, Definition 1.1](https://arxiv.org/pdf/math/9710220#page=3) quantifies over every $C^1$ path, with no restriction on definability or requirement of distinct endpoints. This is essential for the last crossing count. [Lion and Speissegger, Proposition 3.6](https://arxiv.org/pdf/math/0602196#page=18) give membership of the open-domain leaves in the closure.
* **Can relative closedness replace Rolle?** On the punctured plane take the line spanned by $(x-y,x+y)$. The spiral $e^t(\cos t,\sin t)$ is a relatively closed embedded integral leaf. It meets the positive horizontal ray infinitely often. A radial segment between successive hits is everywhere transverse, so it fails the Rolle test.
* **Does one format imply joint definability?** Even for the horizontal distribution, choosing the line $y=\sin t$ for each real parameter $t$ defeats joint definability. The estimate applies to each leaf and any finite list. It gives no arbitrary choice function.

Lean treats the [scalar tower](../../SharpPfaffian/Tower/System.lean) and [costs in its union](../../SharpPfaffian/Tower/Union.lean). The identification with the closure, the geometric argument with leaves and the resulting cost rule are outside the formal claims.

### Would a uniformly cheap analytic germ at every state suffice?

No. [Binyamini, §§1.1–1.2](https://arxiv.org/pdf/2405.16963v1#page=2) explicitly calls the extension unrestricted and already uses rescaled sine to test coefficient size. In §11.5 of this manuscript take $t=n\pi$ and $p_n(y)=1/(1+\cos(ty)/2)$. At **any** real center $c\in[-1,1]$ use $y=c+v$. On the complex disc $|v|<1/t$ both trigonometric entries have absolute value at most $\cosh(1)$, independently of the phase $tc$. Their equations for $t^{-1}\partial_v$ are unchanged. On the real box in $y,z,v$ of radii $2,3,1/(2t)$ the zero test

$$
(y-c-v)^2+(z-p_n(c+v))^2=0
$$

followed by last-coordinate projection gives the local graph at uniformly bounded original cost. Finitely many such intervals cover all attained values. Yet the diagonal still meets the inverse solution in $2n-1$ points. Charging the maximum local cost while leaving the number of charts free cannot suffice. Similarly a full-state holomorphic extension agreeing on a trajectory can depend on later coordinates. It need not extend the analytic **prefix germ** required by the genuinely triangular interpretation of [§7.4.1](https://arxiv.org/pdf/2405.16963v1#page=36).

## Credit and overlap

[Binyamini and Novikov](https://doi.org/10.4171/ICM2022/117) introduced sharp o-minimality and proposed a sharp filtration for restricted Noetherian functions in Conjecture 29.

[Binyamini](https://arxiv.org/abs/2405.16963v1) already gives effective LN zero counts on cells of arbitrary modulus and single-index effective o-minimality. He suggests the reduction to a sharp LN base in §1.9 and discusses the Gabrielov–Vorobjov approach in §7.4. The analytic refinement here is polynomial dependence on *test* degree at fixed original cell and chain format. Section 3 retains his [trajectory multiplicity bound](https://arxiv.org/pdf/1406.1858v2#page=4) as an alternative. The sharp prepared covers in [Binyamini, Carmon and Novikov, Theorem 2.38](https://arxiv.org/pdf/2603.25380#page=14) assume a sharp base with sharp decomposition. Invoking that theorem to establish the initial sharp LN base would be circular without independent bounds. Section 5 constructs the product charts directly.

[Speissegger, Proposition 2.2 and Theorem 2.6](https://arxiv.org/pdf/math/9710220#page=6) give a close precedent for the extremum and transverse-curve argument. [Lion and Rolin](https://www.numdam.org/item/AFST_1998_6_7_1_93_0/), [Wilkie](https://doi.org/10.1007/s000290050052) and [Berarducci and Servi](https://doi.org/10.1016/j.apal.2003.08.001) are key precedents for limits, frontiers and complements. [Gabrielov and Vorobjov, §2](https://www.math.purdue.edu/~gabriea/GabVor2.pdf#page=6) give an algorithm with an oracle and a coordinate change. [Binyamini and Vorobjov, Theorem 1 and Remark 22](https://arxiv.org/pdf/2004.06411#page=11) preserve the coordinate order. [Binyamini, Novikov and Zak, §§5.1–5.3](https://arxiv.org/pdf/2209.10972#page=17) develop the presentation and decomposition strategy.

[Van den Dries and Miller](https://doi.org/10.1007/BF02758635) and [van den Dries, Macintyre and Marker](https://annals.math.princeton.edu/1994/140-1/p05) treat the restricted analytic field with exponentiation. This already gives qualitative o-minimality once one uses the reduct inclusion in Binyamini’s §1.1. [Binyamini, Carmon and Novikov, Theorem 1.4](https://arxiv.org/html/2609.20668v1#S1.SS2) gives sharpness after adjoining unrestricted exponentiation to an analytically generated sharp base with sharp cell decomposition and restricted exponentiation. The distinguishing obligations here are construction of the sharp LN base, its original charges and the simultaneous relative bound. The literature check cannot establish priority.

## Reproducibility

On 21 December 2026 Lean 4.35.0 compiled the [separate supplement](checks/MixedRows.lean) with warnings treated as errors. For both `estimates` and `ln_mixed_extension`, `#print axioms` listed exactly `propext`, `Classical.choice` and `Quot.sound`. The latter theorem invokes the arbitrary-base `mixed_extension`.

All eight [example checks](checks/) passed on the revised sources. The fixed-restriction check covered 14,405 integer and 14,524 half-integer phase levels. It enumerates all levels for $2\le n\le120$ and samples three of each kind for the two larger values of $n$. These rational calculations test the locations and interlacing. The identities and proof for all $n$ are in §11.6.

See the [LN](../../docs/SharpLN.md#reproduce-the-checks), [Pfaffian](../../docs/SharpPfaffian.md#verification) and [scalar-example](../../docs/Extensions.md#rebuild-and-replay) guides for the historical verification records and commands. The mixed-row supplement is separate from those exports. Successful builds and kernel checks leave three particular questions for independent readers. Do the integration currents justify every incidence cancellation in §2? Does the lateral-boundary construction in §4 support the claimed winding estimate with precisely the displayed constants? Can the interpretation of the prefix maps and their domains be reconciled with the intended (147)–(148)? These are different questions from whether Lean accepts the closed propositions.
