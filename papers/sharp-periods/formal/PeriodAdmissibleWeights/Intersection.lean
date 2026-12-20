module

public import PeriodAdmissibleWeights.Compress

@[expose] public section

/-!
# Strictness on the old weight space
-/

noncomputable section

namespace SharpPeriods.AdmissibleWeights

open Set Function

variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]

variable {N : Module.End R V} {X Y : Submodule R V} {c : ℤ} {P : ℤ → Submodule R V}
  (h : Layer N X Y c P)

namespace Layer

include h

variable (t : ∀ j, Test N X Y c P j)
include t

theorem returning (d j : ℕ) (hn : N^(j+d)=0) (m : ℤ) {v : V}
    (hv : v ∈ step N Y c P m) (hr : (N^j) v ∈ X) : (N^j) v ∈ P (m-2*j) := by
  induction d generalizing j v m with
  | zero =>
    rw [add_zero] at hn
    rw [hn,LinearMap.zero_apply]
    exact Submodule.zero_mem _
  | succ d ih =>
    rw [recurrence] at hv
    obtain ⟨x,hx,_,⟨w,hw,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hv
    have next {u : V} (hu : u ∈ step N Y c P (m+2)) (he : (N^j) (N u) ∈ X) :
        (N^j) (N u) ∈ P (m-2*j) := by
      rw [← Module.End.mul_apply, ← pow_succ] at he ⊢
      rw [show m-2*(j:ℤ)=m+2-2*↑(j+1) by omega]
      exact ih (j+1) (by rw [show j+1+d=j+(d+1) by omega]; exact hn) (m+2) hu he
    by_cases e : length c m ≤ j
    · rw [map_add] at hr ⊢
      have p := h.old_term e hx
      refine (P _).add_mem p (next hw ?_)
      simpa only [add_sub_cancel_left] using X.sub_mem hr (h.bound _ p)
    obtain ⟨z,hz,hy,ha⟩ := h.compress t (by omega : j < length c m) hx (h.into _ hw) hr
    have b := stable_power h.before j (h.before hy)
    have eq : (N^j) (x+N w) = (N^j) (x+N z) + (N^j) (N (w-z)) := by
      rw [← map_add,add_assoc,← map_add,add_sub_cancel]
    rw [eq] at hr ⊢
    have a : (N^j) (x+N z) ∈ X := by
      simpa only [add_sub_cancel_right] using X.sub_mem hr b
    exact (P _).add_mem (h.return_term t m j ha a) (next ((step _ _ _ _ _).sub_mem hw hz) b)

/-- The recursive formula preserves the filtration on the old weight
space. No splitting or dimension hypothesis is needed. -/
theorem intersection {n : ℕ} (hn : N^n=0) (k : ℤ) : X ⊓ step N Y c P k = P k := by
  refine le_antisymm (fun v hv => ?_) (le_inf (h.bound k) (h.grow k))
  have q := h.returning t n 0 (by simpa using hn) k hv.2 hv.1
  simpa using q

end Layer

end SharpPeriods.AdmissibleWeights
