# Semialgebraic integrals

Import `PeriodVolumes`. The declarations in this directory belong to
`SharpPeriods.Volumes`.

## Reduction to a single weighted family

[`volume_reduction_verified`](Rates.lean) converts a monotone
primitive recursive bound for weighted volumes into one for the
absolute convergence locus and the graph of the Lebesgue integral there.
The [numerical bound](#numerical-bound-in-arbitrary-dimension) below
supplies the required estimate. `WeightedEstimate.quantified` gives separate bounds for format
and degree. It takes one weighted estimate and a real sign formula for the
partial graph of the integrand. Quantifiers may alternate, and the formula
may be arbitrarily long for a fixed list of tests.

The weighted family has labels $P_0,\ldots,P_\ell,Q$ in independent copies
of the same full coefficient space. On the closed ball of radius two,
$Q>\prod_i P_i$, and on its boundary $P_0<0$. The integral is over the open
ball where every lower label is positive. Its integrand is
$\sqrt{\prod_iP_i/Q}$. It suffices to bound this graph on the
admissible part of **one dense set** of coefficients. In particular,
`generic_dense` allows the complement of a nonzero polynomial's zero set.
`region_budget` gives the sign bound after imposing admissibility.

For the volume approximation in §§4.1–4.3 of the [paper](../../paper.pdf),
Lean lets the ball label vary along with the others. At the limit it
is $1-\sum_j x_j^2$. Lower labels
approach their targets strictly from below on the closed ball. This gives
pointwise convergence even at parameters where a polynomial is identically
zero. The Boolean decomposition treats equality by subtraction and handles
the same exceptional parameters. Neither step discards a parameter set of
measure zero.

- `Subgraphs`, `Measure`, `Improper`, `Signed` prove the signed subgraph
  identity and the criterion for absolute convergence by exhaustion.
- `Boolean`, `Signs`, `Strict`, `Parts`, `Reduction` pass from a quantified
  input formula to bounded strict sign regions.
- `Weighted`, `Arrangement`, `Coordinates`, `Generic`, `Region`, `Limits`,
  `Approach`, `Substitute`, `Universal` prove convergence in coefficient
  space and bound the cost of specialization.
- `Rates` gives the uniform primitive-recursive transformation.

## Numerical bound in arbitrary dimension

[`Bridge.volumes_verified` and `Bridge.integrals_verified`](../PeriodIntegral.lean)
prove uniform bounds using [flat equations for the moments](../../../../docs/SharpPeriods.md#flat-equations-for-weighted-volumes)
on a dense open set and [extension by continuity](../PeriodBridge/Closure.lean).

[`Witness.verified`](../PeriodWitness/Theorem.lean) gives explicit bounds
on both format and degree in the analytic filtration $\Psi$. Write
$U_j(N)=L_0^{\circ j}(2^{20}+N)$, with $L_0(t)=2^{(t+1)^4}$.

- `Witness.weighted_verified` proves [`WeightedBound`](Rates.lean)
  with $U_{223}$. This supplies the premise of `ReductionClaims`.
- For fiber dimension $m>0$, degree cap $d>0$ and $m+d+\ell\le N$,
  $U_{225}(N)$ bounds the weighted graph on the full admissible locus.
- `Witness.integrals_verified` gives $U_{252}(N)$ for the absolute
  convergence locus and the integral graph. Here $N$ bounds the number
  of simultaneous real variables, the number of distinct sign tests
  and their degrees. The coefficients may be arbitrary real numbers.

For separate degree bounds in the sharp filtration, see
[`Templates.tree_verified`](../PeriodTemplates/Tree.lean) and the
[proof guide](../../../../docs/SharpPeriods.md#the-explicit-bound).

## Polynomial integrals on the real line

`Line.polynomial_integrals_verified : Line.Claims` is unconditional.
It gives one effective sharp filtration for all the specified graphs,
the absolute convergence loci and polynomial zero bounds.
`Line.input` constructs the data from a quantified formula and a
polynomial of any degree. A user with a sharper geometric bound on the
number of fiber components can supply it in `Line.Input`.

For $k$ parameters, at most $M$ components per fiber, a sign formula
using $N$ coordinates, test budget $H$ and polynomial degree $d$, the
sharp format is $\max(2k+2M+5,N)$ and the degree is $\max(1,H,d)$.
The automatic bound on $M$ depends only on $N,H$. In particular, increasing
the degree of the integrand does not change the format. The intermediate
`Line.polynomial_cost` works for any family with a bound in the analytic
filtration and a uniform component count.

`Tiling` describes a bounded fiber up to its finitely many endpoints.
`Primitive` integrates a multivariate polynomial in its last variable.
`Tails` proves that on unbounded fibers the only integrable polynomial
is the zero polynomial in that variable. `LineCosts`, `Line` and
`LineTheorem` quantify over endpoints and retain the original degree
charges in the sharp filtration.
