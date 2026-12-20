# Birkhoff–Grothendieck factorization

`SharpPeriods.PureBirkhoff.verified` takes any invertible square matrix `A` over the complex Laurent polynomial ring. It constructs invertible polynomial matrices `W,E` and integers `dᵢ` such that `A(t) E(1/t) = W(t) diag(t^dᵢ)`.

`Factor` clears negative powers. If the resulting west determinant is not a unit, it vanishes at zero. `Column` chooses a dependence at zero and selects an index of least weight in its support. `Change` performs compatible operations in the two polynomial rings. Division of the new west column by the variable lowers the determinant degree. Taking a factorization of minimal degree finishes the proof.

The theorem concerns transition matrices on the two standard charts of the projective line. It does not assert uniqueness of the weights.
