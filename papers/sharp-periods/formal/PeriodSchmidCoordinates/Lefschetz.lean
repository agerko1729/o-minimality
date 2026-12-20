module

public import PeriodSchmidCoordinates.Matrix

@[expose] public section

/-!
# The monodromy isomorphisms on an adapted weight quotient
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


structure Lefschetz (N : Mat r) (d : Fin r → ℤ) : Prop where
  drops : SchmidScale.drops d N
  injective : ∀ (j : ℕ) v,v∈weight d j → N^j *ᵥ v∈weight d (-(j:ℤ)-1) → v∈weight d (j-1)
  surjective : ∀ (j : ℕ) v,v∈weight d (-(j:ℤ)) →
    ∃ w∈weight d j,N^j *ᵥ w-v∈weight d (-(j:ℤ)-1)

variable {l : ℕ} {W : Fin (l+1) → Submodule ℂ V} {c : Fin l → ℤ} {A : End ℂ V}
  (m : RelativeMonodromy.Relative A W c M) {i : Fin l} {d : Fin r → ℤ}
  (B : Frame (W i.castSucc) (W i.succ) r)

include m
theorem lefschetz (h : Aligned B d (c i) M) : Lefschetz (B.matrix A) d := by
  have low := m.stable i.castSucc
  have high := m.stable i.succ
  have test (j : ℤ) (v : V) (hv : v∈W i.succ) :
      v∈RelativeMonodromy.lower W M i (c i+j) ↔ B.q v∈weight d (j-1) := by
    rw [RelativeMonodromy.lower,B.mod_low hv,add_sub_assoc,h]
  constructor
  · apply SchmidScale.drops_of
    intro k
    rw [← h k,← h (k-2),← add_sub_assoc]
    exact B.lowers A low high (m.move _)
  · intro j v hv x
    rw [← h j] at hv
    obtain ⟨w,hw,rfl⟩ := hv
    rw [B.powers A low high j hw.1] at x
    refine (test j w hw.1).mp (m.injective i j w hw ?_)
    rw [sub_eq_add_neg]
    exact (test _ _ (Frame.stable A j hw.1 high)).mpr x
  intro j v hv
  rw [← h (-(j:ℤ)),← sub_eq_add_neg] at hv
  obtain ⟨w,hw,rfl⟩ := hv
  obtain ⟨x,hx,p⟩ := m.surjective i j w hw
  refine ⟨B.q x,?_,?_⟩
  · rw [← h j]
    exact ⟨x,hx,rfl⟩
  rw [B.powers A low high j hx.1,← map_sub]
  apply (test _ _ ((W _).sub_mem (Frame.stable A j hx.1 high) hw.1)).mp
  rwa [← sub_eq_add_neg]


end SharpPeriods.SchmidCoordinates
