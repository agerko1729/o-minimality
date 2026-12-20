module

public import PeriodKashiwaraGlue.Theorem

@[expose] public section

/-!
# Weight filtrations with nonconsecutive centers
-/

noncomputable section

namespace SharpPeriods.KashiwaraWeights

open Set Function Module
open scoped Classical
set_option autoImplicit false

variable {R V E : Type} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup E] [Module R E]
open KashiwaraGlue (Flag Bounded Relative glue)
variable {l : ℕ} (W : Fin (l+1) → Submodule R V) (c : Fin l → ℤ)



def steps (k : ℤ) := ⨆ (i : Fin l) (_ : c i≤k),W i.succ
theorem push (i : Fin l) {k : ℤ} (h : c i≤k) : W i.succ≤steps W c k :=
  le_iSup₂_of_le i h le_rfl

theorem mono : Monotone (steps W c) := fun _ _ t => iSup_le fun i => iSup_le fun u => push W c i (u.trans t)

theorem empty (k : ℤ) (t : ∀ i,c i≠k) : steps W c k=steps W c (k-1) := by
  refine le_antisymm (iSup_le fun i => iSup_le fun h => push W c i ?_) (mono _ _ (by omega))
  have := t i
  omega

variable {W c}
structure Chain (W : Fin (l+1) → Submodule R V) (c : Fin l → ℤ) : Prop where
  first : W 0=⊥
  last : W (Fin.last l)=⊤
  mono : Monotone W
  strict : StrictMono c

namespace Chain
variable (w : Chain W c)
include w
theorem below (i : Fin (l+1)) (k : ℤ) (t : ∀ j : Fin l,j.succ≤ i → c j≤k) :
    W i≤steps W c k := by
  cases i using Fin.cases with
  | zero => rw [w.first];exact bot_le
  | succ i => exact push W c i (t i le_rfl)

theorem bounded : Bounded (steps W c) := by
  obtain ⟨a,ha⟩ := (finite_range c).bddBelow
  obtain ⟨b,hb⟩ := (finite_range c).bddAbove
  refine ⟨KashiwaraWeights.mono W c,⟨a-1,?_⟩,⟨b,?_⟩⟩
  · refine bot_unique (iSup_le fun i => iSup_le fun h => ?_)
    have := ha (mem_range_self i)
    omega
  exact top_unique (w.last.ge.trans (w.below _ _ (fun i _ => hb (mem_range_self i))))

theorem exact_step (i : Fin l) : steps W c (c i)=W i.succ := by
  refine le_antisymm (iSup_le fun j => iSup_le fun h => w.mono (Fin.succ_le_succ_iff.mpr ?_)) (push W c i le_rfl)
  exact w.strict.le_iff_le.mp h

theorem previous (i : Fin l) : steps W c (c i-1)=W i.castSucc := by
  refine le_antisymm (iSup_le fun j => iSup_le fun h => w.mono ?_) (w.below _ _ (fun j t => ?_))
  · have b := w.strict.lt_iff_lt.mp (show c j<c i by omega)
    exact b
  have b := w.strict (show j < i from t)
  omega

theorem at_step (k : ℤ) : ∃ i,steps W c k=W i := by
  obtain ⟨a,t⟩ := w.bounded.first
  induction k using Int.inductionOn' (b := a) with
  | zero => exact ⟨0,t.trans w.first.symm⟩
  | pred _ u _ => exact ⟨0,(bot_unique ((w.bounded.mono (by omega)).trans_eq t)).trans w.first.symm⟩
  | succ k _ ih =>
    by_cases h : ∃ i,c i=k+1
    · obtain ⟨i,u⟩ := h
      exact ⟨i.succ,by rw [← u,w.exact_step]⟩
    rw [empty W c _ (by simpa using h),add_sub_cancel_right]
    exact ih
end Chain


end SharpPeriods.KashiwaraWeights
