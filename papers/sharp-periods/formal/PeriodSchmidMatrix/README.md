# Compactness of the rescaled Hodge decomposition

`SharpPeriods.SchmidMatrix.verified` packages the growth estimate on the centered monodromy filtration, compactness of the projections, and the limit of the form.

The hypotheses in `compact` supply an equivariant Hodge grading on the upper half-plane and integer weights of sum zero. Each coordinate vector belongs to its assigned step of the centered monodromy filtration. At height $t^2$, the Hodge metric is $QJ(t)$, where the orthogonal projections making up the decomposition are self-adjoint for $Q$ and $J(t)$ acts on component $i$ by $(-1)^i$. The result provides a nontrivial filter tending to infinity along which all rescaled projections converge to a decomposition. The limiting Hodge metric is positive definite and the limiting degree operator is self-adjoint for the graded form.

- `Centered` extends the nilpotent-chain bound to the whole monodromy filtration by induction on sums of vectors.
- `Entries` and `Projectors` bound each entry of a signed orthogonal projection, paired with the rescaled form, by two diagonal entries of the rescaled Hodge metric.
- `Limits` obtains simultaneous limits by compactness of closed disks along a common ultrafilter. Summing the components forces the matrix entries of $Q$ with negative weight sum to vanish. The rescaled form converges along the full ray to the matrix retaining the entries with weight sum zero.
- `Positive` uses the constant determinant and the adjugate to recover limits of the projections. Positive semidefiniteness passes to the limit, and invertibility gives positive definiteness.
- `Pieces` passes the decomposition equations and adjoint identities to the limit.

The theorem makes no uniqueness claim for the limiting projections. Constructing the grading and checking equivariance and weight conditions for a given variation are separate steps.
