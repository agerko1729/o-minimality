module

public import PeriodKashiwaraGlue.Open

@[expose] public section

/-!
# The punctual kernel and cokernel carry the limiting weights
-/

noncomputable section

namespace SharpPeriods.KashiwaraGlue

open Set Function Module
open scoped Classical
set_option autoImplicit false

variable {R V E : Type} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup E] [Module R E]


namespace Relative
variable {N : End R V} {W M : Flag R V} (h : Relative N W M)
include h

theorem bound (k j : ℤ) (c : j≤k) {x : V} (t : x∈W j) (p : N x∈M (k-2)) : x∈M k := by
  obtain ⟨a,b⟩ := h.weights.first
  have low (i : ℤ) (s : i≤a) : W i≤M k := ((h.weights.mono s).trans_eq b).trans bot_le
  induction j using Int.inductionOn' (b := a) generalizing x with
  | zero => exact low _ le_rfl t
  | pred _ w _ => exact low _ (by omega) t
  | succ j _ ih =>
    have q : (N^1) x∈W (j+1-1) ⊔ M (k-2*↑(1:ℕ)) := by simpa using (Submodule.mem_sup_right p : N x∈W j⊔M (k-2))
    have u := h.reflect (j+1) 1 k (by omega) t q
    rw [add_sub_cancel_right] at u
    obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp u
    have e : N y∈M (k-2) := by rw [map_add] at p;simpa using (M _).sub_mem p (h.move _ hz)
    exact (M k).add_mem (ih (by omega) hy e) hz

theorem project (k j : ℤ) {x : V} (u : x∈W j) (v : x∈M k) :
    x∈N.range ⊔ (M k ⊓ W k) := by
  induction j using Int.inductionOn' (b := k) generalizing x with
  | zero => exact Submodule.mem_sup_right ⟨v,u⟩
  | pred j b _ => exact Submodule.mem_sup_right ⟨v,h.weights.mono (by omega) u⟩
  | succ j s ih =>
    obtain ⟨y,hy,z⟩ := h.reach (j+1) 1 k (by omega) ⟨u,v⟩
    simp only [pow_one,add_sub_cancel_right,Nat.cast_one,mul_one] at z hy
    have q := h.move _ hy.2
    rw [add_sub_cancel_right] at q
    have w := ih z ((M k).sub_mem q v)
    simpa using Submodule.sub_mem _ (Submodule.mem_sup_left (LinearMap.mem_range_self N y)) w

theorem kernel (k : ℤ) : openShriek N W M k ⊓ N.ker=M k ⊓ N.ker := by
  refine le_antisymm ?_ (le_inf ?_ inf_le_right)
  · rintro v ⟨hv,t⟩
    exact ⟨h.shriek_relative.bound k k le_rfl hv (by rw [LinearMap.mem_ker.mp t];exact Submodule.zero_mem _),t⟩
  rintro v ⟨p,q⟩
  exact Data.central k p (by rw [LinearMap.mem_ker.mp q];exact Submodule.zero_mem _)

theorem cokernel (k : ℤ) : N.range ⊔ openStar N W M k=N.range ⊔ M (k-2) := by
  rw [h.open_formula,star]
  refine le_antisymm (sup_le le_sup_left (sup_le ?_ (inf_le_left.trans le_sup_right))) (sup_le le_sup_left ?_)
  · rintro _ ⟨x,_,rfl⟩
    exact Submodule.mem_sup_left ⟨x,rfl⟩
  intro x hx
  obtain ⟨j,t⟩ := h.weights.last
  have u := h.project (k-2) j (show x∈W j by rw [t];trivial) hx
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp u
  exact Submodule.add_mem_sup ha (Submodule.mem_sup_right hb)
end Relative


end SharpPeriods.KashiwaraGlue
