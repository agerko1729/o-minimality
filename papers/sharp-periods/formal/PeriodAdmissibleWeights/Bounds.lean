module

public import PeriodAdmissibleWeights.Growth

@[expose] public section

/-!
# A finite sum and bounds on the possible degrees
-/

noncomputable section

namespace SharpPeriods.AdmissibleWeights

open Set Function

variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]

variable {N : Module.End R V} {X Y : Submodule R V} {c : ℤ} {P : ℤ → Submodule R V}
  (h : Layer N X Y c P)

namespace Layer

include h

variable {n : ℕ} (hn : N^n=0)
include hn

omit h in
theorem finite (k : ℤ) : step N Y c P k = ⨆ j : Fin n, term N Y c P k j := by
  refine le_antisymm (iSup_le fun j => ?_) (iSup_le fun j => le_iSup _ j.val)
  by_cases e : j < n
  · exact le_iSup (fun i : Fin n => term N Y c P k i) ⟨j,e⟩
  rintro _ ⟨v,_,rfl⟩
  rw [pow_eq_zero_of_le (by omega : n ≤ j) hn,LinearMap.zero_apply]
  exact Submodule.zero_mem _

theorem bottom (k : ℤ) (hk : k ≤ c-n) : step N Y c P k = P k := by
  refine le_antisymm ?_ (h.grow k)
  rw [finite hn]
  refine iSup_le fun j => ?_
  rintro _ ⟨v,hv,rfl⟩
  have hh := h.old_term (j:=j.val) (by unfold length; have := j.isLt; omega) hv
  simpa only [add_sub_cancel_right] using hh

theorem top (k : ℤ) (hk : c+n-1 ≤ k) : step N Y c P k = Y := by
  refine le_antisymm (h.into k) fun v hv => start N Y c P k ⟨hv,?_⟩
  change (N^length c k) v ∈ P _
  rw [pow_eq_zero_of_le (by unfold length; omega : n ≤ length c k) hn, LinearMap.zero_apply]
  exact Submodule.zero_mem _

theorem first : ∃ k, step N Y c P k = ⊥ := by
  obtain ⟨a,ha⟩ := h.low
  refine ⟨min a (c-n),?_⟩
  rw [h.bottom hn _ (min_le_right _ _)]
  exact bot_unique ((h.mono (min_le_left _ _)).trans ha.le)

end Layer

end SharpPeriods.AdmissibleWeights
