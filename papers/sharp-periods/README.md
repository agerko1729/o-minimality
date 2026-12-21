# Effective sharp o-minimality of algebraic period functions

[PDF](paper.pdf) · [LaTeX](paper.tex) · [Lean theorem](formal/README.md) · [Guides by topic](formal/README.md#guides-by-topic) · [Review response](../../docs/ReviewResponse.md#algebraic-periods) · [Internal review](REVIEW.md)

How often can a polynomial relation hold along a branch of a period integral? **Theorem 1.1** gives a bound on the number of connected components of the zero set on the real line. An interval of zeros counts once.

Write $I(t)=\int_{\gamma_t}\omega_t$. Fix a description of the fibers and forms. Let $D$ measure the quantifier-free polynomial tests describing the coefficient map and the branch domain, including cuts. For a real polynomial $P$ of degree at most $r$, the set

$$
\{t\in U:P(t,\Re I(t),\Im I(t))=0\}
$$

has at most $(D+r+2)^e$ components. The exponent depends on the size of the fixed description. It works for every initial cycle. Quantified descriptions of the domain can increase the exponent.

This is one consequence of the paper’s answer to [Novikov’s question about sharp o-minimality for periods](https://ims.nus.edu.sg/wp-content/uploads/2025/11/2025_6-Model-Theory-Scientific-Report-v2.pdf#page=44). One filtration assigns bounds on *format* and *degree* to all sets definable using these scalar periods and real parameters. At fixed format, the component bound is polynomial in the degree. The same structure admits effective sharp cylindrical cell decomposition.

## Which periods?

Restrict a separated complex algebraic family of finite type with a closed marking to a smooth stratum. The pair must satisfy [integral homology tests](formal/PeriodRelativeBettiLocal/Stable.lean) over neighborhoods and paths in all degrees. Local topological products of pairs suffice. On each connected component of a semialgebraic domain $U$, transport one initial homology class and pair it with an algebraic section of the Gauss–Manin bundle. A loop may change the class. **The scalar value must be independent of the path.**

For quantitative bounds, supply a smooth fiber with a closed form, a smooth pair with relative forms, or a finite diagram with a cocycle realizing the pairing and its transport. The description size includes the diagram. The theorem gives no bound for constructing it from equations of a singular pair. Absolutely convergent parameter integrals of real semialgebraic functions satisfy the same graph bounds.

## Reading the paper

- **§§1–2** define the input costs, compare prior work, and illustrate the bounds with a Legendre oval.
- **§§3–4 and Appendix A** explain why arbitrary branches are definable and how explicit presentations give quantitative bounds. The proof reduces integrals to volumes, then approximates those volumes by periods on special covers with computable differential equations.
- **[§4.8](paper.pdf#page=50)** works through the relative period $\log t-(t-1)$ on $1\lt t\lt 2$. Compare the two charts, weighted volume and pole cutoffs with the [Lean proof for the real integral](examples/MarkedLogExample.lean). The [example guide](../../docs/SharpPeriods.md#worked-example-on-the-marked-punctured-line) gives the commands and explains which steps are formalized.
- **§§5–10** derive bounds for quantified formulas from analytic zero estimates. A [short deduction after Proposition 2.1](paper.pdf#page=8) gives the analytic bound from the [log-Noetherian paper](../sharp-ln/README.md). The cost estimates from geometric data in §4 are specific to periods.
- **Appendices B–C** give the size calculations. **Appendix D** gives a direct zero bound for the oval.

## Written and formal results

[Theorem 1.1 in Lean](formal/PeriodTheorem11.lean) proves the scalar result and the simultaneous estimates using equations for moments of weighted volumes. The paper’s cohomology quotient in (4.3), the size calculation in Lemma 4.5 and Saito’s mixed Hodge module theorem in §3 are outside that verification. See the [verification record](../../docs/SharpPeriods.md#verification) for the checked declarations and kernel replays. The manuscript awaits independent peer review.

For real polynomials $p,q$ of degree at most $d\ge1$, the oval has period $4q(t)\mathrm K(p(t))$ on $0<p(t)<1$. Here $\mathrm K$ is the complete elliptic integral of the first kind in the parameter convention. [Lean](checks/ScopeCheck.lean) gives graph cost $(11,4d+8)$ and a component bound $(4d+r+10)^e$ with one exponent for all $d,r,p,q$ and tests. **Appendix D** gives the explicit bound $6r^2+(9d-8)r+2d-1$ for $r\ge1$, of optimal order $r^2+dr$. The maximum for $r=0$ is $d$. This estimate and the Pfaffian estimate in §2.3 are proved only in the manuscript.

## Additional results in Lean

The supplement treats [prescribed mixed Hodge data](../../docs/SharpPeriods.md#mixed-hodge-data), [intrinsic filtrations on curves](../../docs/SharpPeriods.md#intrinsic-filtrations), [boundary admissibility](../../docs/SharpPeriods.md#boundary-admissibility) and [triangular differential systems over periods](../../docs/SharpPeriods.md#triangular-systems-over-periods). The scalar theorem requires no Hodge or weight filtration as input.

## Calculate a bound

Run the [calculator](checks/period_bounds.py) from this directory. For example,

~~~sh
python checks/period_bounds.py elliptic 5 --test-degree 2
~~~

The graph cost is at most $(11,28)$. Appendix D bounds the number of components by **107** on the full domain $0<p(t)<1$.

For general inputs the calculator prints symbolic bounds before and after rescaling the degree. For a sign budget use $D=1+\sum_R(1+\deg R)$ over distinct polynomial tests $R$, treating the zero polynomial as constant.

- `template N D a b` takes the inputs of §1.1 with description size `N`, sign budget `D`, `a` real coefficient slots and `b` real parameter coordinates.
- `quantified N D a b r` covers the case in §4.7. Compute `D` after renaming bound variables. Here `r` is the largest number of bound variables in a single prefix.
- For a rational coefficient map, `affine h L dx b k skeleton dt domain` computes the input budgets. Count `h` real fiber and auxiliary coordinates, `L` real polynomial occurrences of degree at most `dx` supplying all slots, and form degree `k`. Use `skeleton` for the size with coefficient placeholders, `dt` for the maximum degree of slot numerators and denominators, and `domain` for the sum of one plus the degree over distinct domain and subdivision tests.

~~~sh
python checks/period_bounds.py template 6 2 2 1 --elementary
python checks/period_bounds.py affine 1 2 3 1 1 20 2 7 --lean-bound
python checks/period_bounds.py quantified 8 4 2 3 3
~~~

The default is $K(N)=L_1(2^{20}+N)$ as defined on page 2. Use `--elementary` for the manuscript’s 917,504 iterations of $L_0$, or `--lean-bound` for the 630 iterations proved for the [specified formal inputs](../../docs/SharpPeriods.md#realized-periods). The calculator does not validate the input description, evaluate a period or compute the general exponent.

## Rebuild and check

From this directory run `pdflatex -no-shell-escape -halt-on-error paper.tex` three times. Run the following checks with Python 3.8+ and Node.js 18+.

~~~sh
python checks/check_index.py --all --test-mutations
python checks/check_constants.py
python checks/check_new.py
node checks/check_surface.js
~~~

These check arithmetic, the tables of operations and selected examples. Use the [Lean replay instructions](formal/README.md#rebuild-and-replay) to check formal proofs.
