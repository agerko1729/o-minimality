# Effective sharp o-minimality of algebraic period functions

[PDF](paper.pdf) · [LaTeX](paper.tex) · [Lean theorem](formal/README.md) · [Guides by topic](formal/README.md#guides-by-topic) · [Review response](../../docs/ReviewResponse.md#algebraic-periods)

How often can a polynomial relation hold along a branch of a period integral? **Theorem 1.1** gives a bound on the number of connected components of the zero set on the real line. An interval of zeros counts once.

Write $I(t)=\int_{\gamma_t}\omega_t$. Fix a description of the fibers and forms. Let $D$ measure the quantifier-free polynomial tests describing the coefficient map and the branch domain, including cuts. For a real polynomial $P$ of degree at most $r$, the set

$$
\{t\in U:P(t,\Re I(t),\Im I(t))=0\}
$$

has at most $(D+r+2)^e$ components. The exponent depends on the size of the fixed description. It works for every initial cycle. Quantified descriptions of the domain can increase the exponent.

[Novikov](https://ims.nus.edu.sg/wp-content/uploads/2025/11/2025_6-Model-Theory-Scientific-Report-v2.pdf#page=44) proposed sharpness for Abelian integrals and periods as a natural conjecture, leaving the branch convention open. Theorem 1.1 proves it for the scalar branches defined below. One filtration assigns bounds on *format* and *degree* to all sets definable using these scalar periods and real parameters. At fixed format, the component bound is polynomial in the degree. The same structure admits effective sharp cylindrical cell decomposition.

## Which periods?

Restrict a separated complex algebraic family of finite type with a closed marking to a smooth stratum. The pair must satisfy [integral homology tests](formal/PeriodRelativeBettiLocal/Stable.lean) over neighborhoods and paths in all degrees. Local topological products of pairs suffice. On each connected component of a semialgebraic domain $U$, transport one initial homology class and pair it with an algebraic section of the Gauss–Manin bundle. A loop may change the class. **The scalar value must be independent of the path.**

For quantitative bounds, supply a smooth fiber with a closed form, a smooth pair with relative forms, or a finite diagram with a cocycle realizing the pairing and its transport. The description size includes the diagram. The theorem gives no bound for constructing it from equations of a singular pair. Absolutely convergent parameter integrals of real semialgebraic functions satisfy the same graph bounds.

## Reading the paper

- [§1.1](paper.pdf#page=2) defines the input costs and states the general bound. [§1.2](paper.pdf#page=4) compares earlier results.
- [Proposition 2.1](paper.pdf#page=7) deduces the analytic bound from the [log-Noetherian theorem](../sharp-ln/README.md). [Theorem 2.4](paper.pdf#page=9) gives a direct count on the Legendre oval.
- [§3](paper.pdf#page=13) puts scalar period branches in the analytic structure. [Proposition 4.1](paper.pdf#page=19) puts real semialgebraic integrals in the period structure.
- [§§4.4–4.6](paper.pdf#page=21) derive equations for moments of weighted volumes, rule out irregular singularities and bound the size of the resulting graphs.
- [§4.7](paper.pdf#page=28) and [Appendix A](paper.pdf#page=34) explain how to integrate cycles with controlled cost. [§4.8](paper.pdf#page=30) computes the relative period $\log t-(t-1)$ on $1\lt t\lt 2$ in two charts and as a real integral. The [example guide](../../docs/SharpPeriods.md#worked-example-on-the-marked-punctured-line) links the corresponding Lean proof.

## Written and formal results

[Theorem 1.1 in Lean](formal/PeriodTheorem11.lean) proves the scalar theorem, including the simultaneous graph and zero estimates. The manuscript cites formal estimates for the sizes of intermediate constructions. It uses a flow to differentiate the moments, invokes classical regularity and mixed Hodge module theorems, and constructs its final filtration with a larger degree allowance than Lean uses. The [verification record](../../docs/SharpPeriods.md#verification) identifies the declarations checked. The manuscript awaits independent peer review.

For real polynomials $p,q$ of degree at most $d\ge1$, the oval has period $4q(t)\mathrm K(p(t))$ on $0<p(t)<1$. Here $\mathrm K$ is the complete elliptic integral of the first kind in the parameter convention. [Lean](checks/ScopeCheck.lean) gives graph cost $(11,4d+8)$ and a component bound $(4d+r+10)^e$ with one exponent for all $d,r,p,q$ and tests. **Theorem 2.4** gives the explicit bound $6r^2+(9d-8)r+2d-1$ for $r\ge1$, of optimal order $r^2+dr$. The maximum for $r=0$ is $d$.

[Lean](oval-rolle/RolleComparison.lean) compares the actual elliptic integral with the test curve by Rolle’s theorem. For an irreducible factor of degree $m$, it proves the critical point bound $m(m-1)$ when the vertical derivative is nonzero as a polynomial. It constructs a single residual numerator of degree at most $5d+3m-5$. Unless the factor divides it, [affine Bézout](oval-rolle/PlaneBezout.lean) and `LegendreComparison.pieces` give at most $m(5d+3m-5)+2k$ intersections across $k$ supplied disjoint regular graphs. In the divisible case each graph gives at most one component.

The global decomposition, the bound on $k$, the exceptional cases, optimal order and the Pfaffian comparison remain on paper. The [arithmetic proof](oval/Oval.lean) computes 107 and 2,358,251. `LegendreOval.upper` and `example107` still assume the count inequalities in `Inputs`. See the [proof hypotheses and checks](formal/README.md#the-elliptic-integral).

## Additional results in Lean

The supplement treats [prescribed mixed Hodge data](../../docs/SharpPeriods.md#mixed-hodge-data), [intrinsic filtrations on curves](../../docs/SharpPeriods.md#intrinsic-filtrations), [boundary admissibility](../../docs/SharpPeriods.md#boundary-admissibility) and [triangular differential systems over periods](../../docs/SharpPeriods.md#triangular-systems-over-periods). The scalar theorem requires no Hodge or weight filtration as input.

## Calculate a bound

Run the [calculator](checks/period_bounds.py) from this directory. For example,

~~~sh
python checks/period_bounds.py elliptic 5 --test-degree 2
~~~

The graph cost is at most $(11,28)$. Theorem 2.4 bounds the number of components by **107** on the full domain $0<p(t)<1$.

For general inputs the calculator prints symbolic bounds before and after rescaling the degree. For a sign budget use $D=1+\sum_R(1+\deg R)$ over distinct polynomial tests $R$, treating the zero polynomial as constant.

- `template N D a b` takes the inputs of §1.1 with description size `N`, sign budget `D`, `a` real coefficient slots and `b` real parameter coordinates.
- `quantified N D a b r` covers the case in §4.9. Compute `D` after renaming bound variables. Here `r` is the largest number of bound variables in a single prefix.
- For a rational coefficient map, `affine h L dx b k skeleton dt domain` computes the input budgets. Count `h` real fiber and auxiliary coordinates, `L` real polynomial occurrences of degree at most `dx` supplying all slots, and form degree `k`. Use `skeleton` for the size with coefficient placeholders, `dt` for the maximum degree of slot numerators and denominators, and `domain` for the sum of one plus the degree over distinct domain and subdivision tests.

~~~sh
python checks/period_bounds.py template 6 2 2 1
python checks/period_bounds.py affine 1 2 3 1 1 20 2 7 --lean-bound
python checks/period_bounds.py quantified 8 4 2 3 3
~~~

The default is $U_{630}(N)$ from (1.2)–(1.3), for the [specified tree and chart inputs](../../docs/SharpPeriods.md#realized-periods). The `--cover-bound` option uses the [cover construction](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/sharp-periods/paper.tex) and 917,504 iterations. It requires a bound on the **total** description length. A cap on individual trees need not satisfy that condition. The calculator does not validate the input description, evaluate a period or compute the general exponent.

## Rebuild and check

Run `pdflatex -no-shell-escape -halt-on-error paper.tex` three times here. For the iteration counts, rank tests, worked examples and oval arithmetic, run the following with Python 3.8+.

~~~sh
python checks/check_index.py --all --test-mutations
python checks/check_new.py
~~~

See the [Lean instructions](formal/README.md#rebuild-and-replay) for the main proofs and the separate [Rolle comparison](formal/README.md#the-elliptic-integral).

<details>
<summary>Optional tests for the cover proof in review edition 1</summary>

The [cover schedule](checks/edition1/cover_schedule.txt), pole calculations and variable-radius inequalities belong to a separate proof. These tests require Python 3.8+ and Node.js 18+ and run only when explicitly requested.

~~~sh
python checks/edition1/check_index.py --all --test-mutations
python checks/edition1/check_examples.py
python checks/edition1/check_constants.py
node checks/edition1/check_surface.js
~~~

</details>
