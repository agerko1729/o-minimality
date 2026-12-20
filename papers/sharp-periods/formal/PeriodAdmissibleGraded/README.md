# Monodromy trivial on the weight quotients

Suppose that the nilpotent operator $N$ induces zero on
each weight quotient. [The theorem](Theorem.lean) gives

$$
M(N,W)\ \text{exists}\quad\Longleftrightarrow\quad N W_k\subseteq W_{k-2}\quad(\forall k).
$$

Here $W_k$ uses [integer weight labels](Levels.lean). When the
condition holds, [the filtration is $W$ itself](Drop.lean).
This includes [weights spaced by at least two](Spacing.lean),
such as distinct even weights, if $N$ vanishes on the quotients.

[An example](Plane.lean) takes $N(a,b)=(b,0)$ on $\mathbb Q^2$
with the kernel of $N$ as the first nonzero weight. There is
no commuting projection onto the kernel. With labels $0,d$
and $d\ge0$, relative monodromy exists exactly for $d\ge2$.
Thus a nonsplit extension can satisfy the criterion. For
$d=1$ even square-zero monodromy and triviality on the grades
do not suffice. This example is linear algebra and makes no
claim of geometric origin.
