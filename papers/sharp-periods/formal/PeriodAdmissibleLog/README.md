# The logarithm in the boundary monodromy test

For local monodromy $T$ with $(T^e-1)^n=0$ and $e>0$, put

$$
N=\frac{1}{e}\sum_{j=0}^{n-1}
    \frac{(-1)^j}{j+1}(T^e-1)^{j+1}.
$$

[The theorem](Theorem.lean) proves that $N$ is the nilpotent
logarithm of the unipotent part of $T$. In particular $T$ has
a [unique commuting factorization](Canonical.lean) into a
finite-order transformation and a unipotent one. The formula
[is independent](Normalized.lean) of $e$ and $n$, changes sign
under inversion and multiplies by $a$ on passing from $T$ to $T^a$.

The proofs [evaluate rational formal series](Evaluation.lean) at
nilpotent elements of any unital associative rational algebra. Both
[finite inverse identities](Inverse.lean) hold. No analytic branch
of a matrix logarithm is chosen.
