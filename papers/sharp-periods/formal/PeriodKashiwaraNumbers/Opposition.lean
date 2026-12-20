module

public import PeriodKashiwaraNumbers.Dimension

@[expose] public section

/-!
# Addition formula for the two opposed flags in a monodromy grade
-/

noncomputable section

namespace SharpPeriods.KashiwaraNumbers

open Set Function DeligneGeometry
open Deligne (Flags)
open scoped Classical
set_option autoImplicit false

variable {V : Type} [AddCommGroup V] [Module ℂ V]
open KashiwaraLimit (Shift Horizontal grade restrict flags)
open Module (finrank)
variable [FiniteDimensional ℂ V]

variable {X : Flags V} {M : ℤ → Submodule ℂ V} {N : Module.End ℂ V}
variable (a : Monotone M)

def value (X : Flags V) (M : ℤ → Submodule ℂ V) (s : Bool) (k p : ℤ) :=
  jump (M (k-1)) (M k) (X.flag s p)

include a
theorem opposed (k : ℤ) (h : Opposed X M k) (s : Bool) (p : ℤ) :
    value X M s k p + value X M (!s) k (k+1-p)=dim (M k)-dim (M (k-1)) := by
  let A := M (k-1) ⊔ (M k ⊓ X.flag s p)
  let B := M (k-1) ⊔ (M k ⊓ X.flag (!s) (k+1-p))
  have t : M (k-1)≤M k := a (by omega)
  have u : A ⊔ B=M k := by
    refine le_antisymm (sup_le (sup_le t inf_le_left) (sup_le t inf_le_left)) ?_
    simpa only [A,B,sup_assoc,sup_left_comm,sup_comm,sup_idem,sup_left_idem,inf_comm] using h.spans s p
  have v : A ⊓ B=M (k-1) := by
    refine le_antisymm ?_ (le_inf le_sup_left le_sup_left)
    intro x hx
    obtain ⟨y,hy,z,hz,g⟩ := Submodule.mem_sup.mp hx.2
    have e : A≤X.flag s p ⊔ M (k-1) := sup_le le_sup_right (inf_le_right.trans le_sup_left)
    have b : z∈A := by
      rw [← add_sub_cancel_left y z,g]
      exact A.sub_mem hx.1 (Submodule.mem_sup_left hy)
    rw [← g]
    exact (M _).add_mem hy (KashiwaraLimit.separate s p h ⟨hz.2,hz.1⟩ (e b) t)
  have j := dimension A B
  rw [u,v,show dim A=_ from grade_dim _ _ _ t,show dim B=_ from grade_dim _ _ _ t] at j
  unfold value
  omega


end SharpPeriods.KashiwaraNumbers
