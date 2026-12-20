module

public import PeriodHodge.Deck
public import PeriodHodge.Weights
public import PeriodHodge.Integral
public import PeriodHodge.Exponents

@[expose] public section

/-!
# Monodromy of a graded-polarizable integral variation
-/

noncomputable section

open Set Filter Matrix Complex SharpPeriods.Exponential
open scoped Matrix.Norms.Operator ComplexOrder Topology

namespace SharpPeriods.Hodge

variable {r l : ℕ} {M : Mat r}

/-- Graded polarizability in a flat frame on the upper half-plane.
Only the total lattice has to be integral. The extension data between
weight quotients are unrestricted. -/
structure GradedPolarized (M : Mat r) (l : ℕ) where
  weights : Weights r l
  action : weights.Action M
  depth : Fin l → ℕ
  pure : ∀ i, Pure upper (weights.dim i) (depth i)
  isometry : ∀ i, (action.graded i)ᴴ * (pure i).Q * action.graded i = (pure i).Q
  equivariant : ∀ i, ∀ z ∈ upper, ∀ j ≤ depth i,
    action.graded i * (pure i).P j z = (pure i).P j (z+1) * action.graded i

theorem GradedPolarized.circle (G : GradedPolarized M l) : CircleSpectrum M :=
  G.action.circle (fun i => (G.pure i).circle_forward (G.isometry i) (G.equivariant i))

theorem GradedPolarized.quasi (G : GradedPolarized M l) (hi : IntegralMatrix M) :
    QuasiUnipotent M := hi.quasi G.circle

theorem transpose_quasi (hq : QuasiUnipotent Mᵀ) : QuasiUnipotent M := by
  obtain ⟨k, hk, n, hn⟩ := hq
  refine ⟨k, hk, n, ?_⟩
  simpa only [transpose_pow, transpose_sub, transpose_one, transpose_transpose, transpose_zero]
    using congrArg Matrix.transpose hn

/-- Period matrices transport columns of cycles by right multiplication.
On cohomology coordinates the same deck shift acts by the transpose. -/
theorem exponents {A : ℂ → Mat r} {c : ℝ} (F : Disc.LogSolution A c) (ha : ContinuousAt A 0)
    (G : GradedPolarized F.Mᵀ l) (hi : IntegralMatrix F.Mᵀ) :
    ∃ q : List ℚ, q.length = r ∧ Lattice.factors (RingHom.id ℂ) (A 0) q = 0 :=
  F.factors ha (transpose_quasi (G.quasi hi))

end SharpPeriods.Hodge
