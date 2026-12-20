# Reciprocal hyperelliptic coordinates

[`SharpPeriods.PureHyperelliptic.verified`](../PeriodPureHyperelliptic.lean)
computes the canonical Betti filtration for a smooth separated quasi-compact
complex scheme with the indicated two affine charts and empty marked part.
The chart transition sends `x` to `1/x` and `y` to `y/x^(g+1)`.
Both charts have equation `y² = f(x)`. The branch polynomial is reciprocal
of weight `2g+2` and admits Bézout coefficients for `f` and `f'/2`.

* [Branch](Branch.lean) constructs the overlap and the transition of the
  regular Kähler generators. [Polynomial](Polynomial.lean) gives the
  example `f(x) = x^(2g+2) + 1` for every natural `g`.
* [Deltas](Deltas.lean) and [Rows](Rows.lean) separate the constant and linear
  coefficients in `y`. The functions have twists 0 and `−g−1`,
  and the differentials have twists `g−1` and −2.
* [Degeneration](Degeneration.lean) proves a strictness criterion for arbitrary
  two-chart curves. [Strict](Strict.lean) checks it by proving that global
  functions are constant and a Laurent derivative has residue zero.
* [Highest](Highest.lean) and [Holomorphic](Holomorphic.lean) give coordinates
  on the highest effective filtration step. In degree 1 they read the
  coefficients in the basis `x^j dx/y` for `0 ≤ j < g`.

The Betti numbers in degrees 0, 1 and 2 are `1, 2g, 1`. Higher cohomology
vanishes. The first Hodge step in degree 1 has dimension `g`.
The linear equivalence in the entry point reads any filtered representative
through perfect integration. Opposition and polarizability require a further
argument about the real structure.
