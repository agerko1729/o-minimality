module

public import PeriodKashiwaraGlue.Reflect

@[expose] public section

/-!
# Surjectivity onto lower monodromy steps modulo the previous original weight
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

theorem approximate (k : ℤ) (j : ℕ) (i : ℤ) (t : i+j ≤ k) {v : V} (u : v∈W k⊓M i) :
    ∃ x∈W k⊓M (i+2*j),(N^j) x-v∈W (k-1) ⊔ M (i-1) := by
  let r := (k-i).toNat
  have a : i=k-r := by unfold r;omega
  have b : j≤r := by omega
  rw [a] at u
  obtain ⟨w,p,q⟩ := h.surjective k r v u
  refine ⟨(N^(r-j)) w,⟨stable_power (h.stable k) _ p.1,?_⟩,?_⟩
  · rw [show i+2*j=k+r-2*↑(r-j) by omega]
    exact move_power h.move _ p.2
  rw [power_add,show j+(r-j)=r by omega,a]
  exact q

theorem reach (k : ℤ) (j : ℕ) (i : ℤ) (t : i+j ≤ k) {v : V} (u : v∈W k⊓M i) :
    ∃ x∈W k⊓M (i+2*j),(N^j) x-v∈W (k-1) := by
  obtain ⟨a,ha⟩ := h.relative.first
  have start (s) (e : s≤a) (x : V) (hx : x∈W k⊓M s) :
      ∃ y∈W k⊓M (s+2*j),(N^j) y-x∈W (k-1) := by
    have z : x=0 := (h.relative.mono e).trans_eq ha hx.2
    exact ⟨0,Submodule.zero_mem _,by simp [z]⟩
  induction i using Int.inductionOn' (b := a) generalizing v with
  | zero => exact start _ le_rfl _ u
  | pred i hi _ => exact start _ (by omega) _ u
  | succ i _ ih =>
    obtain ⟨w,hw,e⟩ := h.approximate k j (i+1) t u
    rw [add_sub_cancel_right] at e
    obtain ⟨y,hy,g⟩ := represent (h.weights.mono (by omega : k-1≤k))
      ((W k).sub_mem (stable_power (h.stable k) j hw.1) u.1) e
    obtain ⟨x,hx,q⟩ := ih (by omega) hy
    refine ⟨w-x,Submodule.sub_mem _ hw ⟨hx.1,h.relative.mono (by omega) hx.2⟩,?_⟩
    rw [map_sub]
    convert (W (k-1)).sub_mem g q using 1;abel
end Relative


end SharpPeriods.KashiwaraGlue
