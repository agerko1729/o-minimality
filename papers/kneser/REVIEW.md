# Review of the Kneser preprint

Internal historical review · [Recorded text at e59218c](https://github.com/agerko1729/o-minimality/blob/e59218c1977310c9bdafeb4676821e824a471b3b/papers/kneser/REVIEW.md) · [Review edition 1 and response](../../docs/ReviewResponse.md)

For Kneser, references below to §6.5 and §§6.1–6.4 refer to the [reviewed PDF](https://github.com/agerko1729/o-minimality/blob/e59218c1977310c9bdafeb4676821e824a471b3b/papers/kneser/paper.pdf). The finite proof is in §6.2 of review edition 1 and the longer descent is in Appendix A.

21 December 2026 · [Version before the first review](https://github.com/agerko1729/o-minimality/tree/222ed5bd4a13b45f0dd0a6e81e2a80a47bfc39b8/papers/kneser) · [Verification record](../../docs/AdversarialReview.md)

## Follow-up on readability and attribution

I reviewed the [manuscript at fb3934c](https://github.com/agerko1729/o-minimality/blob/fb3934c4b43d27b8d650f6bd800fc442e1f91a5b/papers/kneser/paper.tex) again. The following objections prompted changes to the exposition and references. The numbered results and equations are unchanged.

* **How closely did Padgett anticipate Theorem 1.1?** Her [January 2022 talk, slide 2](https://www.fields.utoronto.ca/talk-media/1/51/88/slides.pdf#page=2) proposed proving o-minimality of precisely this expansion. Her [Hardy field theorem](https://arxiv.org/pdf/2211.06736#page=2) gives eventual ordering of one-variable terms in a language with derivatives and their inverses. Section 1 understated this connection. The revision credits her formulation, explains why zeroing the tetration symbol below 0 gives the same definable sets, and disclaims quantifier elimination in her language. It identifies [Fu’s compatible, locally finite triangulation assumption](https://arxiv.org/pdf/2604.03477v2#page=13), credits van den Dries and Miller for [o-minimality of the base](https://doi.org/10.1007/BF02758635) and cites their [correction concerning exponential bounds](https://doi.org/10.1007/BF02762093). [Krapp–Kuhlmann](https://doi.org/10.1016/j.apal.2024.103541) is cited by journal edition and the version used for theorem numbering.
* **Whose proof is being adapted?** The citations left readers to find the corresponding arguments among hundreds of Lean files. Sections 1–6 now link the theorem and seven proof steps to the [public source revision](https://github.com/archernikov/abel-formalization/tree/acf1a5a138aa966e1380e4af3100e6c286d00fe6), using the [joint attribution](https://github.com/archernikov/abel-formalization/blob/8edcec87696bda6a7253221a3007da97d1db4b65/README.md). The reading guide precedes the literature discussion. Readers skipping the longer descent now get the induction’s conclusion in §6.5 itself and a worked example extracting three separated growth rates from a size variable and two derivatives.
* **What does the complex part add?** The discussion of finite Julia systems omitted [Paulsen’s original polynomials, pp. 86–87](https://koreascience.or.kr/article/JAKO201611639306363.pdf#page=6). It now distinguishes those from [Unal’s convergence announcement](https://zenodo.org/records/25332789). Sections 8–9 credit the [earlier characterization and transition map](https://mizugadro.mydns.jp/PAPERS/2011uniabel.pdf#page=4) and isolate the failed inference on p. 71. They explain how the steps in [Kneser’s construction](https://gdz.sub.uni-goettingen.de/download/pdf/PPN243919689_0187/LOG_0008.pdf#page=8) change the functional equation and why the series correction leaves Satz 9 intact.

Two limits remain. The shifted-exponential manuscript is private, so the comparison concerns its public formalization. Lean checks a specified interpretation of Kneser’s domain and branch. The reader still has to compare that specification with the German text. Section 10 links to a [fixed revision of the proof guide](https://github.com/agerko1729/o-minimality/blob/fb3934c4b43d27b8d650f6bd800fc442e1f91a5b/papers/kneser/lean/PROOF.md) and individual Lean modules. Section 10.2 gathers the additional claims proved only on paper.

## Assessment of the revised manuscript

I found no counterexample to Theorems 1.1–1.3 as stated. I would reject
several tempting readings of them. The objections below include
actual counterexamples to weaker assumptions. The previous manuscript
also gave an obsolete account of what Lean verifies and understated
earlier work. The [revised article](https://github.com/agerko1729/o-minimality/blob/e59218c1977310c9bdafeb4676821e824a471b3b/papers/kneser/paper.pdf) separates the claims.
This is an AI review. It does not establish priority or substitute for
independent human refereeing.

### Tests of the mathematical claims

| Objection | Resolution in the paper |
| --- | --- |
| In Theorem 1.2, can one choose any analytic seed on the closed interval with the correct endpoint values? | No. The linear seed from $1$ to $e$ has positive slope but gives a corner at every positive integer when propagated. [Krapp and Kuhlmann, Theorem 3.6](https://arxiv.org/pdf/2305.04607v2#page=9) already found an obstruction at second order for the exponential seed. Their non-o-minimality theorem concerns a different choice from Kneser's. The hypothesis of Theorem 1.2 is about two-sided germs. See Remark 2.3. |
| Can strict increase replace $T'>0$? | No. Composing $T_K$ with $t-\sin(2\pi t)/(2\pi)$ gives an analytic strictly increasing solution whose derivative vanishes precisely at the integers of the domain. This defines an infinite discrete set. See Remark 2.3. |
| Does the argument put all solutions in one o-minimal structure? | Impossible. The agreement set of two distinct normalized solutions and its complement are both unbounded above. The revised argument needs no analyticity. The [new Lean proof](checks/Simultaneous.lean) constructs the definable agreement set from the two partial graphs. |
| Does counting isolated zeros establish o-minimality? Do critical points of the cube parametrization lose zeros? | Section 3 identifies the uniform fibre and complement theorems. The localized algebra is smooth even though the zero-extended restrictions can jump. The graph equations have an invertible Jacobian in the **added** variables. |
| Does the formal induction allow shifted Abel arguments to reach zero? | The [regular-zero statement](lean/AbelFormalization/RestrictedRegularZeroInduction.lean) requires [strict positivity](lean/AbelFormalization/RestrictedAbelJets.lean) throughout the **closed** cylinder. The paper uses a coordinate analytic on the full line. For the graph construction in §3, all arguments are at least one. The revised lower cutoff $1/2$ also satisfies the formal condition, as in [Short/Analytic.lean](lean/Short/Analytic.lean). |
| Can the separation and descent use only the initial power gaps? | No. Set $s_2=\exp(s_1)$ and let $s_1$ diverge. The initial gap holds but the Abel equation and its derivative give two independent exact relations. This contradicts the proposed strict height bound for two indices. The new example in §6.1 explains why §4.3 must also compare different logarithmic depths. With the gaps restored, the example $s_i(\nu)=T(i\nu)$ attains the largest permitted height at every stage. |
| Is the descent just an ascending chain of ideals? | The evaluations of the derivatives change, so this shortcut has no justification. Section 6.1 localizes, contracts the **whole** ideal and specializes. Only the coefficient contractions form an ascending chain in §6.2. The new table traces $(xA'(x))'$ through three logarithms to $-A'(\log^{\circ 3}x)$. In §6.2 the sums of maximum and minimum weights bound the number of changes of the polynomial. Recurrence forces the final polynomial to be homogeneous and invariant in every chosen block. |
| Can the sequence proof cancel arbitrary coefficients modulo the stabilized ideal? | No. In the new §6.2 example $wt$ alternates between $0$ and $1$. Neither factor of $(wt)(wt-1)$ is negligible at any fixed depth. The proof removes terms with negligible coefficients before taking the least weight. The triangular substitution stays invertible over a ring with zero divisors. Cancellation of the first derivatives uses their separate inverse bounds. |
| Does the chord construction silently assume a continuous kernel on the closed square, or univalence on the boundary? | Neither is available at the start. The kernel concentrates at the vertices. The endpoint mass and norm bound in §7.3 give a contraction on continuous densities. The disk estimate in §8.1 treats tangential approaches. The count of representatives in §§8.2–8.3 uses both the arc identification and local multiplicity. The truncation estimate does not bound numerical quadrature error. |

The sign of the boundary jump has an independent check. Use the constant
density $1$, writing $J_1,V_1$ for the upward chord and arc integrals of
§7.4. Cauchy's formula gives $V_1-J_1=1$ in the interior. Taking limits
from the interior gives $J_1(a)=-1/2$ and
$J_1(R)=-\arctan(b/(R-a))/\pi$. Since $b/(R-a)=\cot(b/2)$, the sum
$J_1+V_1$ increases by $b/\pi=1-m(0)$ from $a$ to $R$. An opposite
jump sign in §7.4 would fail even this test.

### How far must the logarithmic comparisons go?

The earlier argument compares all fixed depths because it may repeatedly select one block forever. That does **not** mean an unbounded list of comparisons is necessary to estimate the height at a specified stage. Section 6.5 gives a second proof. For initial jets of order $d_i$, comparing depths $0,\ldots,d_i$ across indices suffices. If $k_i>0$ the range for that block is $k_i,\ldots,k_i+d_i-1$. The shorter route uses the definitions through (6.1) and skips the single-polynomial descent and Lie elimination.

* **Can one differentiate the errors?** No. [Boshernitzan, Proposition 3.12 and (3.13)](https://gdz.sub.uni-goettingen.de/download/pdf/PPN356261603_0030/LOG_0031.pdf#page=11) supply the asymptotics of the iterated logarithmic derivatives. The proof differentiates *formal rational expressions* before inserting the approximate jet. The scale change gives entrywise error $O(e^{-u})$ at $u=\log x$. There are finitely many arithmetic operations, with divisors bounded below by inverse powers of $u$. The resulting loss is at most a power of $u$.
* **Can a change to the fraction field discard an entire component?** The fraction field of the germ ring is used only to count independent variables. In the evaluated localization the old jet variables are Laurent polynomials in the new growth variables. All inverted elements have reciprocals bounded by powers of the starting scale. No arbitrary germ gets inverted. The extension of the negligible ideal stays negligible, and the contraction to bounded coordinates retains its height lower bound.
* **Where does the strict inequality come from?** With $n$ variables and $|I|$ blocks, the size and jet coordinates supply $n-|I|$ separated rates. The Abel value from the slowest block supplies one more. Forgetting the last step from negligibility at that scale to ordinary convergence to zero loses the contradiction. The [Lean supplement](checks/Simultaneous/Height.lean) proves the height inequality for any such two rings with a common localization, bounded evaluations, the scale gaps, and the inclusion in the first negligible ideal. This retains the saturation argument from the [Abel project](lean/AbelFormalization/SaturatedSpecializationHeight.lean). The analytic substitution, estimates for the jets and optimality calculation remain on paper.
* **Can one omit the last comparison?** For two order-$d$ exact jets at $s_1$ and $s_2=\exp^{\circ r}s_1$ the height at depth zero is $\max(1,d+2-r)$. The upper bound counts distinct growth rates. The matching lower bound eliminates $r-1$ intermediate arguments from the $d+1$ exact relations between the jets and Abel values. When $r=d$ every required comparison except $(0,d)$ holds, yet the height is two. Already at $d=1$ the two relations are visible in §6.1.

In the last example the elimination prime is in fact the **entire** negligible ideal. It contains the Abel relation, so has height at least one. The lower bound by elimination is $d+2-r$. Together they meet the upper bound on the height of $H$. Any proper enlargement of the prime would increase the height. Thus every negligible relation here vanishes exactly on a tail.

Positive depths can also require the last comparison. Set $k_1=0$, $k_2>0$ and $s_2=\exp^{\circ(k_2+d-1)}s_1$. There are $d-1$ steps from $x_2$ to $s_1$. Since $X_2$ is absent, all $d-1$ intermediate symbols are new. The $d$ jet equations and $t_2-t_1=k_2+d-1$ give height at least two after elimination. For $d=1$ the jets agree directly and there are no new symbols. Only the pair $(0,k_2+d-1)$ fails the separation test.

**How many comparisons for two initial blocks?** For equal orders $d$, group the pairs by $j'-j$. It suffices to compare once per difference at the deepest available pair, since a power gap survives simultaneous exponentiation. In the absence of any other separation hypothesis, at least $2d+1$ pairs are needed. If difference $r\in[1,d]$ is missing, the example above passes all the remaining comparisons and has height at least two. Swap the blocks for negative differences. If difference zero is missing, use two identical arguments and jets. The relations between just the sizes and the Abel values already give height two.

### What changes under Hermite interpolation?

The upper bound by counting rates tolerates the errors in (5.2). **The matching lower bound can fail even at a shift of one.** In the exact-jet example take $d=r=2$, $X_1=x$, $P=e^x$, $X_2=M=e^P$. Keep the first jet exact. Interpolate the second at $0,0,1$. The height falls from two to one. Here is a way to check this change without computing a tower numerically.

Write $a_j=A^{(j)}/j!$ as in the paper. The first derivatives are exact. The change of jet in §5 gives three rational functions of the stage variables,

$$
 P=\frac{Y_{11}}{M Y_{21}},\qquad
 B_1=\frac{Y_{11}}{P}=a_1(P),\qquad
 B_2=\frac{Y_{12}-Y_{11}/2}{P^2}=a_2(P).
$$

The node at one gives $Y_{22}=A(M+1)-A(M)-A'(M)=a_2(M)+a_3(M)+O(M^{-4})$. Use the third coefficient of the jet substitution twice,

$$
 B_3^*=M^3Y_{22}-M(B_2-B_1/2)+B_2-B_1/3
       =a_3(P)+O(M^{-1}),
$$

$$
 C=P^3 B_3^*+Y_{12}-Y_{11}/3=a_3(x)+O(P^3/M).
$$

The shift reveals a third derivative at $x$, with error $o(x^{-4})$. Apply the order-three substitution of §6.5 to $x,Y_{11},Y_{12},C$. The resulting $q_0,q_1,q_2$ at $\log x$ give the successive power gaps in

$$
                 M,\ P,\ x,\ q_0,\ q_1,\ q_2,\ t_1 .
$$

Modulo $t_2-t_1-2$ these seven rational coordinates recover the original variables. Indeed invert the jet substitution, then solve the displayed formulas for $Y_{22}$ and $Y_{21}$. Thus they generate the rational function field of seven independent variables. In any nonzero polynomial in these coordinates the lexicographically largest monomial dominates. All coordinates diverge and are bounded by powers of $M$, so a nonzero rational function cannot be negligible at $M$. Consequently $H=(t_2-t_1-2)$. This calculation is outside Lean.

### Can the two edge images certify univalence?

No. [Trappmann and Kouznetsov, Definition 3 and Criterion 1, p. 68](https://mizugadro.mydns.jp/PAPERS/2011uniabel.pdf#page=4)
omit the two fixed points from the initial region. Their
[Criterion 3, p. 71](https://mizugadro.mydns.jp/PAPERS/2011uniabel.pdf#page=7)
requires the imaginary part of the normalized Abel map along the
initial curve to increase strictly from $-\infty$ to $+\infty$.
This gives Criterion 2 on a rectifiable curve. Indeed the image is a
graph over the imaginary axis, disjoint from its translate by $1$.
The false step on [p. 71](https://mizugadro.mydns.jp/PAPERS/2011uniabel.pdf#page=7)
is the inference from injectivity on the two open edges to injectivity
throughout the region. The authors invoke Theorem 4.8 of
[Markushevich’s *Theory of Functions of a Complex Variable*, their reference 8](https://mizugadro.mydns.jp/PAPERS/2011uniabel.pdf#page=12).
I have not checked that edition. The counterexamples concern this
inference with the two vertices omitted. They leave the uniqueness
theorem under Criterion 1 intact.

#### An elementary example in a strip

Put $Z(w)=\tan(\pi w/6)$ and $f(z)=(\sqrt{3}z+1)/(\sqrt{3}-z)$.
Then $Z(w+1)=f(Z(w))$. The strip $0\le\Re w\le1$ maps to the
initial region bounded by $Z(iy)=i\tanh(\pi y/6)$ and $f(Z(iy))$,
with the fixed points $\pm i$ omitted. Indeed $Z$ is a Möbius
function of $e^{\pi i w/3}$, which fills a sector of angle $\pi/3$.
The ends go to $\pm i$. There are no poles or repeated values of $Z$
even on $0\le\Re w\le2$, so the only pairs $z,f(z)$ in the region
lie on the two edges.

$$
W(w)=w+\frac{\cos(2\pi w)}{4\pi},\qquad
G(Z(w))=W(w)-W(1/2).
$$

This holomorphic Abel map vanishes at $Z(1/2)$. On the real interval
it has positive derivative since $W'\ge1/2$ there. On either edge
$\Im G(Z(w))=\Im w$, as required by Criterion 3. Yet $W'$ vanishes
at $w=1/4+i\,\operatorname{arcosh}(2)/(2\pi)$, an interior point,
so $G$ cannot be injective. The failed inference is visible along
another approach to the very same upper vertex.

$$
\Im W(1/4+iy)=y-\frac{\sinh(2\pi y)}{4\pi}\longrightarrow-\infty
\qquad(y\to+\infty).
$$

#### Counterexamples on Kneser’s chord for the ordinary exponential

Section 8.5 proves repeated values for prescribed interior points. Here we additionally prescribe finite limits of the real parts on the two edges.

Use the region $\Omega$, the vertices $\zeta=a+ib,\bar\zeta$, and
the map $F$ constructed in §§7–8. Fix **any** upper interior point
$z_0$ and any $\lambda\in\mathbb R$. We construct a holomorphic
Abel map $G$ on $\Omega$ with $G(1)=0$ and $G'>0$ on $[a,R]$,
where $R=e^a$. It satisfies Criterion 3 on the original chord,
yet $G(z_0)=G(\bar z_0)=\lambda$. Varying $\lambda$ gives distinct
maps. The proof uses the tiling by $F$ in §8.3 and does not appeal
to uniqueness in §8.4.

**Pass to the punctured plane.** Set

$$
X=\mathbb C\setminus\{0\},\qquad V(z)=e^{2\pi i F(z)},\qquad
u(s)=a+ib\tanh s,\quad w(s)=F(u(s)),\quad v(s)=V(u(s))
\quad(s\in\mathbb R).
$$

Adding $h(V(z))$ to $F(z)$ for any $h$ holomorphic on $X$ preserves
the edge increment. We will control $h$ and its first derivative
along $\Gamma=v(\mathbb R)$ while prescribing values off $\Gamma$.

Here are explicit coordinates on $X$. Write $t=b\tanh s$ and
let $0\le r\le1$. Set

$$
y=(1-r)t+rR\sin t,\qquad
x=a+r\big(\sqrt{R^2-y^2}-a\big).
$$

This parametrizes $\Omega$ homeomorphically. Recover $r$ from the
second formula, then $t$ from the first, which increases from $-b$
to $b$ since $b<\pi/2$ and $R\sin b=b$. The two sides are $u(s)$
and $\exp u(s)$. Identify $r=0$ with $r=1$. By §8.3 the map
$(r,s)\mapsto V(x+iy)$ is then a continuous bijection from the
cylinder onto $X$. It is proper since $x+iy$ tends uniformly in $r$
to the vertices as $s\to\pm\infty$, and §8.1 gives
$|V|\to0,\infty$, respectively. Thus it is a homeomorphism.
The curve $\Gamma$ is $r=0$, the unit circle is $s=0$ by §8.2,
and $J(\xi)=1/\bar\xi$ acts by $s\mapsto-s$ with $r$ unchanged.
Since $F'$ never vanishes on the chord, $v'\ne0$ and $\Gamma$ is
a closed real-analytic embedded curve in $X$.

**Prescribe the change on the chord.** We have
$\Im w'(0)=bF'(a)>0$. Choose a smooth even function $0\le\rho\le1$
equal to zero near $0$ and to one outside a small interval where
$\Im w'>0$. Set

$$
\eta(0)=0,\qquad \eta'=(1-\rho)\Im w'+\rho,\qquad
q(v(s))=-\rho(s)\Re w(s)+i\big(\eta(s)-\Im w(s)\big).
$$

By reflection $\eta$ is odd, $\eta'\ge c>0$ for some constant $c$,
and $q(J\xi)=\overline{q(\xi)}$ on $\Gamma$. In particular $q=0$
near $v(0)$. The target for the new imaginary part on the chord is
$\eta$.

Write $E_d$ for the compact annulus $|s|\le d$ in the cylinder
coordinates. Put $p=V(z_0)$, which is off $\Gamma$ and the unit
circle. Choose $\delta>0$ so small that $q$ vanishes on
$\Gamma\cap E_{2\delta}$ and $p,Jp$ lie outside $E_{2\delta}$.
On $K=E_\delta\cup\{p,Jp\}$ prescribe $q=0$ on the annulus,
$q(p)=\lambda-F(z_0)$ and $q(Jp)=\overline{q(p)}$.

**Check the approximation hypotheses.** We use
[P. E. Manne, E. F. Wold and N. Øvrelid, Theorem 3.1 (i), (i)′ and (iv), p. 576](https://link.springer.com/content/pdf/10.1007/s00208-010-0605-4.pdf#page=6).
It allows arbitrarily small positive continuous tolerances on
values on $K\cup\Gamma$ and first derivatives on $\Gamma$, with
exact interpolation at finitely many points of $K$.

* $X$ is Stein and the curve is totally real, since its real
  tangent line contains no complex line. The prescribed data
  have a smooth extension to $X$, locally constant near $K$,
  with complex-linear differential along $\Gamma$. Indeed, invert
  $v$ locally to obtain a holomorphic coordinate $s+i\tau$.
  For $g=q\circ v$ extend by $g(s)+i\tau g'(s)$ there.
  A smooth partition of unity preserves the differential along
  the curve because the local values agree there. The data vanish
  on an open subarc containing $\Gamma\cap E_\delta$.
* To check holomorphic convexity, put $\Gamma_n=\Gamma\cap E_n$.
  Neither $\Gamma_n$ nor $E_d\cup\Gamma_n$ encloses a relatively
  compact complementary component in $X$. Every point outside
  can move off $r=0$ and escape to a cylinder end. Adding the
  two isolated points in $K$ leaves such paths available.
  These compact sets equal their holomorphic hulls by Runge's
  theorem with poles allowed at $0,\infty$. For example, approximate
  zero on the compact set and one at any further point.
  Taking unions over $n$ proves that $\Gamma$ and $K\cup\Gamma$
  are holomorphically convex. For the exhaustion $E_j$ of $X$,
  the hull of $E_j\cup\Gamma$ adds no points at all. This verifies
  the bounded exhaustion hulls condition of
  [Definition 2.1, p. 573](https://link.springer.com/content/pdf/10.1007/s00208-010-0605-4.pdf#page=3).

**Obtain the repeated value.** Interpolate exactly at $1,p,Jp$. On
$\Gamma$ take value error less than $1/(1+|s|)$ and derivative
error less than $c/(2(1+|v'(s)|))$.
Make the value error uniformly small on $E_\delta$. Average the
approximant with its conjugate composed with $J$ to get a
holomorphic $h$ with $h(J\xi)=\overline{h(\xi)}$. It retains the
interpolated values. Since $Jv(s)=v(-s)$, the chain rule gives
$|((h-q)\circ v)'|<c/2$ after averaging. The annulus is also
$J$-invariant. By Cauchy's estimate on disks of a common positive
radius in $E_\delta$ about points of the unit circle, we can ensure
$|h'|<1/(4\pi)$ on that circle.

Now put $G=F+h\circ V$. It is real on the real interval, $G(1)=0$,
and the real ratio $G'/F'=1+2\pi i Vh'(V)$ there exceeds $1/2$.
The derivative of $\Im G(u(s))$ exceeds $c/2$, so it increases
onto $\mathbb R$. At both ends the real parts on the chord and
arc tend to $0$ and $1$, respectively, by the value estimate.
Interpolation gives $G(z_0)=G(\bar z_0)=\lambda$.

In fact $H(t)=t+h(e^{2\pi i t})$ is a real analytic function with
$H(0)=0$, $H(t+1)=H(t)+1$ and $H'>1/2$. Thus $H\circ A_K$ gives
the real continuation of $G$ with range $(-2,\infty)$, and its
inverse satisfies Theorem 1.2. Different prescribed values of
$\lambda$ give different real continuations by the identity theorem.
Even among these real solutions, Criterion 3 cannot select Kneser's.

Integer translates of $G(\Omega)$ still cover the whole plane. Indeed
$H$ extends to a nonconstant entire function. If it omitted one value,
it would omit all integer translates of that value, impossible by
Picard. Now apply $H$ to the tiling for $F$ and use $G=H\circ F$.
The failed requirement of Criterion 1 is injectivity.

These examples do not contradict uniqueness under Criterion 1. We have checked the identification in Theorem 5 only for base $e$. For the present region §8.1 controls all approaches to both vertices of the constructed map. Section 8.4 uses positivity throughout the upper half of the region for a competitor, as follows from reality, the increment and injectivity.

#### A repair for this particular region

Section 8.6 shows **injectivity on the region alone suffices** for a normalized holomorphic Abel map, even without reality. There is also a repair of the boundary test. If the number of interior preimages of each value has a common finite bound, the two imaginary limits on the chord suffice. In particular all the chord counterexamples above for the ordinary exponential have **unbounded valence**. None of these assertions is part of the Lean comparison.

Here are the two delicate steps.

1. In the coordinate of the constructed map at most $O(r+1)$ tiles meet a disk of radius $r$. This follows from the two-sided vertex asymptotic for $F$, with no growth assumption on the competitor. The entire transition map has bounded spherical area on **each tile**, by the interior preimage count. The edges have planar area zero. The classical Ahlfors–Shimizu area formula, written out there, gives at most exponential growth on disks. Hence in $W(w)=w+h(e^{2\pi i w})$ the correction $h$ is a Laurent polynomial.
2. With injectivity on each tile including its edges, $W'$ cannot vanish on a common edge. A nearby point on the edge would share its value with another point of at least one of those two tiles. The zero-free Laurent polynomial for $W'$ has constant coefficient $1$ and hence equals $1$. In the second test a pole of $h$ would force the wrong sign infinitely often at one end of the chord, since $\Re F$ tends to $-\infty$ at both ends. The straight strip in the elementary example lacks this last property.

The argument needs the proved tiling by $F$. A functional equation on pairs in the source gives no automatic information about an arbitrary pair of points in the image that differ by $1$. Sections 8.2–8.3 justify this change of coordinates for the exponential.

#### Is the index range on Kneser's last page possible?

[Kneser, p. 67](https://gdz.sub.uni-goettingen.de/download/pdf/PPN243919689_0187/LOG_0008.pdf#page=13) announces, without proof, an absolutely convergent series in $s=z-\zeta$ with exponents $m+2\pi i n/\zeta$, $0\le m\le n$, after subtracting $\zeta^{-1}\log s$. Read literally, the index range is impossible. Apart from the constant, every term is $o(s)$ since $\Re(2\pi i/\zeta)>1$. This estimate holds for the sum on both edges. Compare absolute values at one small fixed radius and argument $-\pi/2$. Increasing the argument decreases the modulus factor from the complex exponent. For $s=-it$, $t\downarrow0$, the edge increment would therefore be

$$
\frac1\zeta\log\frac{e^{\zeta+s}-\zeta}{s}+o(s)
=1+\frac{s}{2\zeta}+o(s).
$$

It must be exactly $1$. This objection uses only the edge identity. In §9.3 the linearization independently gives $c_{10}=1/(2\zeta(1-\zeta))$. Its contribution cancels the extra first-order term. Taking $m,n\ge0$ independently gives a convergent series with the indicated principal powers. The correction descends to the punctured disk in the tiled coordinate. The weak vertex estimate suffices to make the puncture removable, so there is no use of the stronger expansion to prove the tiling. The periodic series has a direct precedent in [Levenstein’s 2010 algorithm](https://tetrationforum.org/showthread.php?tid=487) and [Paulsen, (4)–(5)](https://doi.org/10.1007/s10444-018-9615-7). The index correction concerns the printed series only. The construction and Satz 9 do not use it.

**Does injectivity have to hold even on the edges?** The last argument of §9.3 shows that interior injectivity alone suffices if the holomorphic extension and the edge identity are retained. The existence of the constant term makes the horizontal width of the tile asymptotic to one in the coordinate $\Re w+(a/b)|\Im w|$. Integer translates cannot cover the middle half at large heights, so it belongs to the open tile. At a pole end fixed small disks there map over a neighborhood of a value of modulus $r$ and argument $\pm(a/b)\log r+\mathrm{const}$. Two pole ends reach the same value along a sequence. A regular opposite end instead gives values approaching a fixed direction, which the rotating phase meets arbitrarily far out. The disk estimate is essential. Merely matching the two limiting directions would not produce two actual preimages. This proof and the vertex series are outside Lean.

### Attribution and formal scope

* [Kneser, (11) and (12), pp. 61–62](https://gdz.sub.uni-goettingen.de/download/pdf/PPN243919689_0187/LOG_0008.pdf#page=7). If both $z,e^z$ are in the open upper half-plane, the forward equation holds **exactly** in $0<\Im z<\pi$. In particular it fails at $\zeta+2\pi i$. Read the sentence preceding Satz 6 with this restriction. The theorem there uses the equation for the principal logarithm. The [new Lean checks](checks/Simultaneous.lean) assume this equation and injectivity on the upper half-plane. The [historical comparison](formal/KneserKoenigs.lean) supplies those properties and proves existence.

* The kernel in §7.2 has a direct precedent in [Carleman's 1932 lecture, p. 148](https://www.mathunion.org/fileadmin/ICM/Proceedings/ICM1932.1/ICM1932.1.ocr.pdf#page=156). The revised article gives the algebraic identity for the chord and arc and cites [Zverovich and Litvinchuk, (3.6)](https://doi.org/10.1070/RM1968v023n03ABEH003774) for the inhomogeneous boundary problem. The contour has corners, the increment changes sign there, and the kernel on the diagonal has a simple pole at each end. Solvability for smooth data would leave this case open. The explicit contraction estimate is essential to the integral proof. [Kneser, p. 67](https://gdz.sub.uni-goettingen.de/download/pdf/PPN243919689_0187/LOG_0008.pdf#page=13) expressly gives his stronger vertex expansion without proof. Section 8.1 proves the leading asymptotic. Section 9.3 gives the corrected series as above.
* [Bonet and Domański, Theorems B and 4.2](https://link.springer.com/article/10.1007/s00020-014-2175-4) give real Abel existence without critical points and describe periodic freedom. The previous bibliography omitted them. [Padgett, Theorem 1.2](https://arxiv.org/pdf/2211.06736#page=2) gives a Hardy field closed under composition. The previous description mentioned only eventual ordering. Neither result by itself gives the assertion about arbitrary quantifiers for this particular solution.
* Section 6 now derives the one-variable bound from [Boshernitzan, pp. 267–268 and 278](https://gdz.sub.uni-goettingen.de/download/pdf/PPN356261603_0030/LOG_0031.pdf#page=11). The multivariable proof adapts the work of **Artem Chernikov, Elliot Kaplan and Adele Padgett**. The [September revision](https://github.com/archernikov/abel-formalization/tree/acf1a5a138aa966e1380e4af3100e6c286d00fe6) credited Chernikov alone. The [December 19, 2026 update](https://github.com/archernikov/abel-formalization/blob/8edcec87696bda6a7253221a3007da97d1db4b65/README.md) credits all three. The private manuscript was unavailable for this review. The [public formalization](https://github.com/archernikov/abel-formalization/blob/acf1a5a138aa966e1380e4af3100e6c286d00fe6/AbelFormalization/Statement.lean) names one shifted-exponential generator in the language but already allows analytic coefficients in the proof. Comparison of the 568 files against the pinned Git tree confirms the inventory below. The original records retain their attribution as of the pinned revision.
* Section 3 uses the smooth case of [Ambroży's theorem](https://www.impan.pl/shop/publication/transaction/download/product/85569). The step in §4.2 uses the Khovanskii–Rolle method. The [Leeds abstract](https://logic.leeds.ac.uk/events/adele-padgett-mcmaster-university/) documents the earlier approach using Lion's criterion. [Fu, Theorems 1.1 and 2.8](https://arxiv.org/pdf/2604.03477v2) impose a regularity condition.
* [Trappmann and Kouznetsov, Criterion 1 and Theorem 5](https://mizugadro.mydns.jp/PAPERS/2011uniabel.pdf#page=10) already use the same region and a covering condition. Their proposed reduction to conditions on the edge images fails by the [counterexamples above](#can-the-two-edge-images-certify-univalence). Theorem 1.3 here requires reality and injectivity throughout $\Omega$, with no covering or vertex estimate for the competitor.
* The original [graph theorem](lean/Short/KneserSpec.lean) alone allows an empty graph. [Realization](lean/Short/UnconditionalStatement.lean) forces existence. In the separate [challenge](lean/CrossCheck/Challenge.lean) the interpretation really uses the zero-extended inverse and all cube restrictions. Free values off the domain of an arbitrary solution in [RealTheorem](lean/Short/FullStatement.lean) are discarded by the language.
* The previous article incorrectly described the historical identification, now in §§9.1–9.2, as outside Lean. The separate [identification theorem](formal/KneserHistoryQuestion.lean) quantifies over normalized branches and uniformizers and proves their existence. Compare [Kneser, pp. 62–66](https://gdz.sub.uni-goettingen.de/download/pdf/PPN243919689_0187/LOG_0008.pdf#page=8). His $c$ is our $\zeta$. His equation (15) selects the branch. The scan uses (16) twice, for the increment $c$ of $\psi$ on p. 64 and the increment $1$ of $\Psi$ on p. 66. Satz 9 calls the second equation (17). Section 9 now derives the positive sign and parabolicity of the induced translation for **any** half-plane coordinate, by conjugating $z\mapsto z+1$ with a real Möbius automorphism. The left limit in the paragraph before Satz 9 then gives the shift $+2$. Reading the domain in his text as the interior of the full cell union is an interpretive step. The Lean theorem proves the interior equality for the specified cells.

### What still needs independent review

For the comparison of §§4–6, the [proof guide](lean/PROOF.md) links
to the upstream derivative formula, grouping of arguments, stabilization
of ideals and backward propagation. A change from $1+x$ to $x$ in
the scale of the jets preserves the triangular substitution. It changes
where the inverse iterates are defined. No single threshold works
simultaneously for all ordinary logarithm depths. The sequence argument
requires a fixed finite depth for each eventual estimate, even if
some indices are selected infinitely often.

The most consequential differences between the written and formal
arguments are the sequence argument in §§4–6, the direct Lie calculation,
the exact leading coefficient at the vertex, and the Jordan separation
argument in §9. The kernel checks the formal routes to the conclusions.
It cannot certify those alternative derivations or historical priority.
The title theorem also has the shorter route through Satz 9, its preceding normalization and §§2–6. The new application of Carleman approximation in §8.5 deserves independent scrutiny.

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
