module

public import PeriodSchmidCoordinates.Degree

@[expose] public section

/-!
# A zero-sum monodromy frame on each true weight quotient
-/

noncomputable section

namespace SharpPeriods.SchmidCoordinates

open Set Function Module Matrix
open Exponential (Mat)
open Hodge (Vec)
open SchmidScale (weight)
open scoped Classical
set_option autoImplicit false

variable {V : Type} [AddCommGroup V] [Module ℂ V] {r : ℕ}
  {L U : Submodule ℂ V} {M : ℤ → Submodule ℂ V}


structure Claims : Prop where
  frame : ∀ {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V] {l : ℕ}
    {A : End ℂ V} {W : Fin (l+1) → Submodule ℂ V} {c : Fin l → ℤ} {M : ℤ → Submodule ℂ V},
    Monotone W → RelativeMonodromy.Relative A W c M → ∀ i : Fin l,
    ∃ (r : ℕ) (B : Frame (W i.castSucc) (W i.succ) r) (d : Fin r → ℤ),
      Aligned B d (c i) M ∧ Lefschetz (B.matrix A) d
  centered : ∀ {r : ℕ} {d : Fin r → ℤ} {N : Mat r},Lefschetz N d → IsNilpotent N →
    weight d=RelativeMonodromy.centered N.mulVecLin ∧ ∑ i,d i=0

theorem verified : Claims := by
  refine ⟨?_,fun h s => ⟨h.canonical s,h.sum⟩⟩
  intro V _ _ _ l A W c M w h i
  obtain ⟨r,B,d,t⟩ := frame (w (Fin.castSucc_le_succ i)) h.monotone h.first.choose_spec h.last.choose_spec (c i)
  exact ⟨r,B,d,t,lefschetz h B t⟩


end SharpPeriods.SchmidCoordinates
