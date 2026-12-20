# Strict rational specialization of a boundary extension

[`SharpPeriods.Specialization.verified : Claims`](Theorem.lean)
proves a local criterion for an algebraic connection to have a logarithmic
lattice with rational exponents. The inputs concern the filtered extension.
Finite generation, spanning on the puncture and the residue annihilator of
the logarithmic lattice are conclusions. The construction applies to a
smooth hypersurface with a chosen normal derivative, including a point on
a smooth curve.

## Input and proof

* [Localization](Localization.lean) uses a stalk $N$ and its localization
  $M=N[1/t]$. A finite rank on the puncture and an exhaustive increasing
  filtration $F$ give one step $F_p$ whose image spans there. Sections of
  $N$ killed by powers of $t$ are allowed.
* [Coherence](Coherence.lean) proves that for every $\alpha>0$ the image
  of $V^\alpha$ on the puncture equals the image of $F_p\cap V^\alpha$.
  Multiply a section by enough powers of $t$ to put it in $F_p$, use
  strictness to divide inside $F_p\cap V$, and cancel in $M$. Coherence
  of $F_p$ and Noetherianity give finite generation.
* [Nilpotence](Nilpotence.lean) and [Interval](Interval.lean) convert
  local nilpotence on the rational grades in $(0,1]$ into a single
  residue annihilator. The Euler operator $t\partial_t$ has exponent
  $\alpha-1$ when $\partial_t t$ has exponent $\alpha$.
* [Jets](Jets.lean), [Order](Order.lean) and [Graph](Graph.lean)
  derive these properties from strict specialization on the graph of
  $t=g$. The summand at $\partial_t^j$ has filtration $F_{p-j-1}$.
  The proof removes the highest normal derivative from a lift of a
  constant section while preserving both filtrations and its image
  under multiplication by the target coordinate. The two Euler actions
  differ by a term in the next grade.
* [Weights](Weights.lean) derives positive strictness on the mixed graph
  from strictness on its weight quotients and compatibility of $F,W,V$.
  [Extension](Extension.lean) uses the actual localization map and
  compatibility of the algebraic Euler actions.

## Sources and scope

The left-module conventions and graph operations follow
[Saito, *A young person's guide to mixed Hodge modules*, §§2.1, 3.1,
B.3 and B.6](https://arxiv.org/pdf/1605.00435).
The graded version of strictness uses only part of the compatibility
condition on three filtrations. The criteria omit polarization, the
perverse sheaf, relative monodromy filtrations and Hodge structures.

[Curve](Curve.lean) allows every map into the fraction field of an algebraic
curve, including places without an affine center. Its hypothesis
`Extends` supplies the filtered extension of each **algebraic pullback**.
Specialization at divisors inside an affine chart alone does not address
places at infinity. A comparison of punctured analytic local systems alone
does not identify the meromorphic connections there.
[Saito, *Mixed Hodge modules*, §§3.27, 4.1–4.2](https://ems.press/journals/prims/articles/3552)
treats algebraic extendability and the operations on algebraic mixed Hodge
modules. For admissible variations on curves and the role of ramified
covers see [Saito, *On the definition of mixed Hodge modules*, §3.2(iii)–(iv)](https://arxiv.org/pdf/1307.2140).
The Lean criterion in this folder does not identify an arbitrary
Gauss–Manin connection with the underlying module of such an object.
