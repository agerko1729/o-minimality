module

public import PeriodGeometry.Quasi

@[expose] public section

/-!
# Monodromy on a finite weight filtration

Coordinates on a graded piece are given by a quotient map with the
specified kernel. No invariant splitting is used.
-/

noncomputable section

open Matrix Module SharpPeriods.Exponential

namespace SharpPeriods.Hodge

/-- An increasing weight filtration, reindexed from the zero step. -/
structure Weights (r l : ℕ) where
  sub : Fin (l+1) → Submodule ℂ (Fin r → ℂ)
  first : sub 0 = ⊥
  last : sub (Fin.last l) = ⊤
  increasing : Monotone sub
  dim : Fin l → ℕ
  proj : ∀ i : Fin l, sub i.succ →ₗ[ℂ] (Fin (dim i) → ℂ)
  onto : ∀ i, Function.Surjective (proj i)
  kernel : ∀ (i : Fin l) (v : sub i.succ), proj i v = 0 ↔ v.val ∈ sub i.castSucc

namespace Weights

variable {r l : ℕ} (W : Weights r l)

def Preserves (M : Mat r) : Prop := ∀ i v, v ∈ W.sub i → M *ᵥ v ∈ W.sub i

/-- Action on the actual quotients of the weight filtration. -/
structure Action (M : Mat r) where
  stable : W.Preserves M
  graded : ∀ i, Mat (W.dim i)
  compatible : ∀ (i : Fin l) (v : W.sub i.succ),
    W.proj i ⟨M *ᵥ v.val, stable _ _ v.property⟩ = graded i *ᵥ W.proj i v

variable {W} {M : Mat r} (A : W.Action M)

theorem Action.eigenvalue {a : ℂ} (h : (endo M).HasEigenvalue a) :
    ∃ i, (endo (A.graded i)).HasEigenvalue a := by
  obtain ⟨v, hv, hn⟩ := h.exists_hasEigenvector
  have he : M *ᵥ v = a • v := End.mem_eigenspace_iff.mp hv
  suffices ∀ j, v ∈ W.sub j → ∃ i, (endo (A.graded i)).HasEigenvalue a from
    this (Fin.last l) (by simp [W.last])
  intro j
  induction j using Fin.induction with
  | zero => simp [W.first, hn]
  | succ i ih =>
    intro h
    let x : W.sub i.succ := ⟨v, h⟩
    by_cases hzero : W.proj i x = 0
    · exact ih ((W.kernel i x).mp hzero)
    · refine ⟨i, End.hasEigenvalue_of_hasEigenvector ⟨End.mem_eigenspace_iff.mpr ?_, hzero⟩⟩
      change A.graded i *ᵥ W.proj i x = a • W.proj i x
      rw [← A.compatible, ← map_smul]
      apply congrArg
      exact Subtype.ext he

theorem Action.circle (h : ∀ i, CircleSpectrum (A.graded i)) : CircleSpectrum M := by
  intro a ha
  obtain ⟨i, hi⟩ := A.eigenvalue ha
  exact h i a hi

end Weights

end SharpPeriods.Hodge
