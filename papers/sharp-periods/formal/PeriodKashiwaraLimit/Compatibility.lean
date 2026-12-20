module

public import PeriodKashiwaraLimit.Above

@[expose] public section

/-!
# Induction in monodromy degree giving simultaneous lifts in both Hodge flags
-/

noncomputable section

namespace SharpPeriods.KashiwaraLimit

open Set Function DeligneGeometry
open Deligne (Flags)
open scoped Classical
set_option autoImplicit false

variable {V : Type} [AddCommGroup V] [Module ℂ V]


variable {X : Flags V} {M : ℤ → Submodule ℂ V} {N : Module.End ℂ V}
variable {L U : Submodule ℂ V} {c : ℤ}
namespace Layer
variable (h : Layer X M N L U c)
include h

theorem step (k : ℤ) (t : Lifts X M L U (k+2)) : Lifts X M L U k := by
  by_cases v : k<c
  · exact h.below 1 (by omega) (by simpa using t)
  let r := (k-c+1).toNat
  have b : (r:ℤ)=k-c+1 := by dsimp [r];omega
  apply h.above r (by omega)
  apply h.below (r+1) (by omega)
  rwa [show k-2*(r:ℤ)+2*(↑(r+1):ℤ)=k+2 by omega]

theorem lifts (k : ℤ) : Lifts X M L U k := by
  obtain ⟨a,ha⟩ := h.last
  have v : ∀ j,a≤j → Lifts X M L U j :=
    fun j t => after (top_unique (ha ▸ h.mono t))
  by_cases e : k≤a
  swap
  · exact v k (le_of_not_ge e)
  suffices Lifts X M L U k ∧ Lifts X M L U (k+1) from this.1
  induction k,e using Int.leInductionDown with
  | base => exact ⟨v a le_rfl,v (a+1) (by omega)⟩
  | pred j hj ih =>
    exact ⟨h.step (j-1) (by rw [show j-1+2=j+1 by omega];exact ih.2),by simpa using ih.1⟩

theorem intersection (s : Bool) (p k : ℤ) :
    (flags X L U).flag s p ⊓ grade M L U k=L ⊔ (X.flag s p ⊓ restrict M U k) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨y,hy,t⟩ := h.lifts k s p x hx
    exact Submodule.mem_sup.mpr ⟨x-y,t,y,hy,sub_add_cancel _ _⟩
  exact sup_le (le_inf le_sup_left le_sup_left) (fun _ hx =>
    ⟨Submodule.mem_sup_right ⟨hx.2.1,hx.1⟩,Submodule.mem_sup_right hx.2⟩)
end Layer


end SharpPeriods.KashiwaraLimit
