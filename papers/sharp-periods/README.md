# Effective sharp o-minimality of algebraic period functions

[Read the paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Adversarial review](REVIEW.md) · [Lean proof and verification record](../../docs/SharpPeriods.md)

This research draft addresses [Dmitry Novikov’s question about periods](https://ims.nus.edu.sg/wp-content/uploads/2025/11/2025_6-Model-Theory-Scientific-Report-v2.pdf#page=44) for **single-valued scalar algebraic periods on semialgebraic domains**. The scalar value must agree along all paths to the same endpoint. The cycle may have monodromy. The theorem concerns one filtration of the resulting expansion of the real field with real parameters. External peer review is pending.

**[Theorem 1.1 has a Lean proof for geometric periods.](formal/PeriodTheorem11.lean)**
The closed theorem `SharpPeriods.theorem11` gives effective sharp
o-minimality and cell decomposition. In that same filtration Lean
proves the graph and zero bounds for smooth absolute periods, smooth
relative periods, supplied finite diagrams and absolutely convergent
parameter integrals of real-valued semialgebraic functions. The
cost requires a presentation including the forms and branch
restrictions. For singular pairs it includes a diagram realizing
the pairing and transport. The [calculator](#calculate-a-bound)
compares the bounds from two proofs.

The two proofs use different differential equations for volumes.
Lean proves the simultaneous estimates for its specified inputs.
It does not certify the paper’s character calculation in (4.3),
the size estimate for its records in Lemma 4.5 or the general
mixed Hodge module theorem used in §3. The new
[elliptic example in Lean](checks/ScopeCheck.lean) places the
cost $(11,4d+8)$ of Proposition 2.3 in the geometric filtration
of Theorem 1.1. For this example the zero-set bound is
$(4d+r+10)^e$ with one exponent for every substitution and
weight of degree at most $d\ge1$ and every test of degree at most $r$.
For the fixed oval, Appendix D gives the explicit bound
$6r^2+(9d-8)r+2d-1$ and examples proving that the order
$dr+r^2$ is optimal for $r\ge1$. The maximum for $r=0$ is $d$.
Section 2.3 gives a shorter Pfaffian proof of a larger bound.
Both estimates are outside Lean. Section 4.7 shows why the
small cost alone gives a much larger universal exponent.

The [geometric comparison](../../docs/SharpPeriods.md#geometric-periods)
constructs the regular algebraic differential module on the entire
smooth Betti stratum of an arbitrary pair, using the relative rational
direct image with the perverse shift by the dimension of the stratum.
The family is first restricted to a stratum with local products or
stable integral relative homology over neighborhoods and paths.
Every regular realization gives exactly the same scalar graphs, even
when the cycle has monodromy. The proof needs no input of a mixed
Hodge structure. Intrinsic scalar periods of smooth locally trivial
affine families already [define all the same sets](formal/PeriodMixedLanguage/README.md).

## Additional results in Lean

For [prescribed mixed Hodge data](../../docs/SharpPeriods.md#mixed-hodge-data),
Lean gives a [necessary and sufficient condition](formal/PeriodHodgeArcs/README.md)
for algebraization on any regular realization. It proves an
[equivalence of categories](formal/PeriodMixedEquivalence/README.md)
on the smooth stratum, with strict comparison of morphisms.

**[Canonical filtrations and boundary admissibility](../../docs/SharpPeriods.md#intrinsic-filtrations).**
Lean constructs the mixed structures of closed curve pairs in all
degrees. For any separated complex pair of finite type, it constructs
functorial candidate filtrations on relative H¹, proves that a single
reduced closed subscheme of dimension at most one computes both
and gives an exact rank criterion for existence. The criterion holds
for finite products of path-connected curve pairs with arbitrary
product markings.

Both disc conditions hold after stratification for families including
isotrivial curves with moving marks and affine families with rational
curve fibers. For graded-polarized systems satisfying the
[smooth-stratum conditions](../../docs/SharpPeriods.md#boundary-admissibility),
Lean characterizes the tests by the unique limiting mixed structure and the weights
on the differential extensions. The rank equality for all pairs and
Saito’s general mixed direct-image theorem remain open in Lean.

The [Lean supplement](formal/README.md) also proves the polydisc and
Legendre results, the partition lower bound and the regular real zero
criterion. [Triangular differential systems](../../docs/SharpPeriods.md#triangular-systems-over-periods)
can be adjoined over geometric periods while preserving the sharp
graph bounds. See the [verification record](../../docs/SharpPeriods.md#verification)
for the dependency audit, kernel checks and export checksum.

## Reading the paper

The [companion log-Noetherian manuscript](../sharp-ln/README.md) treats a broader class of differential systems. Section 1.2 identifies the arguments the papers share and the [version used for comparison](https://github.com/agerko1729/o-minimality/tree/ade139c338ec91cee69dcf8412bd0aa5afc3d408/papers/sharp-ln).

- **Theorem 1.1 and §1.1** specify the data, including a de Rham representative, the coefficient map and all branch cuts. Singular pairs require a smooth diagram realizing the pairing and its transport.
- **§1.2** compares earlier results, including the different degrees in planar Abelian-integral bounds. **Proposition 2.3** gives a small direct estimate for a Legendre period.
- **§§3–4** derive graph costs from the input. Lemma 4.5 gives $A_T \le L_0^{\circ 917504}(t) \le L_1(t)$, where $t=2^{20}+N$. Index one is least for the specified sum over a common cylindrical partition of the whole slot space. The optimal cost of the graph remains open. The tables in §§2.4 and 4.6 add fixed numbers of iterations. Appendix B bounds the dependent constructions, and Appendix C lists the outputs and inputs of the independent calls. Section 4.7 gives the degree before and after rescaling and treats quantified branch domains.
- **Theorems 7.1 and 8.1** give the analytic zero estimate and the passage to arbitrary formulas. The proof of Theorem 8.1 ends in §10. Appendix A handles finite diagrams.

## Rebuild and check

From this directory, run the following command three times. The references and the figure are in the source.

```sh
pdflatex -no-shell-escape -halt-on-error paper.tex
```

For the Lean proof, follow the [build and replay instructions](../../docs/SharpPeriods.md#verification) from the repository root. The smaller checks below use Python 3.8+ and Node.js 18+ with no external packages.

```sh
python checks/check_index.py --all --test-mutations
python checks/check_constants.py
python checks/check_new.py
node checks/check_surface.js
python checks/period_bounds.py template 6 2 2 1
python checks/period_bounds.py template 6 2 2 1 --elementary
python checks/period_bounds.py template 6 2 2 1 --lean-bound
python checks/period_bounds.py elliptic 5
python checks/period_bounds.py elliptic 5 --test-degree 2
python checks/period_bounds.py affine 1 2 3 1 1 20 2 7
python checks/period_bounds.py quantified 8 4 2 3 3
```

`check_index.py` reads `paper.tex` and cross-checks the public index against the calculator. It adds the unit counts for successive operations, takes the maximum for alternatives and matches all 19 independent lists to earlier calls in Appendix C. `--test-mutations` tries 268 deliberate errors in memory and verifies that each is rejected. Coverage of the geometric procedures and the size bounds on the elementary operations require the mathematical argument.

## Calculate a bound

Use `python checks/period_bounds.py template N D a b` for the size and sign budget in §1.1, with `a` real coefficient slots and `b` real parameter coordinates. For a prenex semialgebraic description, use `quantified N D0 a b r`. Count distinct polynomials after the renaming in §4.7. Use the largest number of bound variables in any one prefix for `r`.

For a rational coefficient map, use `affine h L dx b k skeleton dt domain`. Here `h` includes all real fiber and auxiliary graph coordinates, `L` counts real polynomial occurrences of degree at most `dx`, `k` is the form degree and `skeleton` is the placeholder size. These occurrences must supply all slots. The slot numerators and denominators have degrees at most `dt`. The sum of one plus the degree over distinct domain and subdivision tests is `domain`.

The calculator prints $K(N)=L_1(2^{20}+N)$ symbolically. For
`template`, `affine` and `quantified` you can choose a smaller bound.

* `--elementary` uses the manuscript's 917,504 iterations of $L_0$.
* `--lean-bound` uses 630 iterations for the
  [three explicit presentations and semialgebraic integrals](../../docs/SharpPeriods.md#realized-periods).
  The input sizes must bound a presentation of the indicated kind.

The choice changes the format and the degree before rescaling.
The calculator does not check the presentation, run Lean, evaluate
periods or compute the general zero-count exponent. For `elliptic 5`
the direct bound on format and degree is `(11, 28)`. Adding
`--test-degree 2` gives an upper bound of 107 components for
the fixed oval on the full domain $0<p(t)<1$. The calculator
also displays the alternative Pfaffian estimate of 2,358,251.
