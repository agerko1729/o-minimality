# Coefficients and rational parameter maps

[`Slots.verified`](Claims.lean) counts real coefficient slots,
checks polynomial expansion in the real expression syntax and
bounds substitution by rational functions of the parameters.

For $L$ polynomials of degree at most $d$ in $h$ variables, the
dense array has $L\binom{h+d}{h}$ real slots. Complex coefficients
use twice as many. [Recovery](Complex.lean) is exact, including
zero coefficients. [Expansion](Template.lean) bounds the written
size by $16(s+b+h+a+d+k+2)^4$, with the index costs included.

[Substitution](Substitution.lean) tracks the original domain tests,
nonvanishing denominators and the graph equations. For $a$ slots,
domain budget $D_U$ and map degree $d_t$ one may use
$D=1+D_U+2a(d_t+2)$. The format can be fixed independently of
$d_t$. [The prices](Applications.lean) hold simultaneously for
the three period presentations and for absolutely convergent
parameter integrals.
