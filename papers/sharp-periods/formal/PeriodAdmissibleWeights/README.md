# When does the relative monodromy filtration exist?

Let $N^n=0$ and let $0=W_0\subseteq\cdots\subseteq W_l=V$
be $N$-invariant, with nondecreasing integer centers $c_i$
on $W_{i+1}/W_i$. The [relative filtration](../PeriodRelativeMonodromy/Relative.lean)
must satisfy $N M_k\subseteq M_{k-2}$. On each weight quotient,
$N^r$ must induce an isomorphism from the grade of $M$ at
$c_i+r$ to the grade at $c_i-r$.

[The theorem](Theorem.lean) characterizes existence by at most
$l\max(n-1,0)$ submodule inclusions. It works over a commutative
ring. In finite-dimensional rational vector spaces the operations
are sums, intersections, images and inverse images of linear maps.
There is no requirement for a splitting commuting with $N$.

Suppose the current filtration on $X=W_i$ is $P$. Start with the
zero filtration on $W_0$. Write $Y=W_{i+1}$, $c=c_i$. Test

$$
 X\cap N^rY \ \subseteq\ P_{c-r-1}+N^r X
 \qquad(0<r<n).
$$

[Equivalently](Lift.lean), every element of $Y/X$ killed by
$N^r$ has a representative $u\in Y$ with $N^r u\in P_{c-r-1}$.
For each $a$ let $s=\max(0,a-c+1)$ and put
$B_a=Y\cap (N^s)^{-1}P_{a-2s}$. Take the new filtration to be

$$
 P'_k=\sum_{0\le j<n}N^j B_{k+2j}.
$$

The [recursion](Tower.lean) uses only $N,W,c$ and also makes
sense when a test fails. If every test passes, it
[preserves the preceding steps](Intersection.lean) and the
last step [satisfies the relative axioms](Relative.lean).
Conversely, the graded isomorphisms force the
[primitive lifts](Primitive.lean), and the recursion
[recovers every intersection](Recover.lean) $W_i\cap M_k$.
The [failure criterion](Criterion.lean) gives a vector and a
bounded power witnessing nonexistence. Even before the tests,
the recursion is [natural for maps](Covariance.lean) preserving
the initial data.

For a particular variation, the inclusions have to be proved
for its monodromy and its weight filtration. Quasi-unipotence
by itself supplies the nilpotence bound only.
