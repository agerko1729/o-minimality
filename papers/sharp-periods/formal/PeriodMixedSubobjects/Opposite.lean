module

public import PeriodKashiwaraGlue.Theorem
public import PeriodKashiwaraLimit.Theorem

@[expose] public section

/-!
# The canonical opposite to one step of a mixed complex filtration
-/

noncomputable section

namespace SharpPeriods.MixedSubobjects

open Set Function Module
open Deligne (Flags)
open DeligneGeometry (Opposed)
open KashiwaraGlue (Bounded Flag)
open scoped Classical
set_option autoImplicit false

variable {V E : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]



structure System (V : Type) [AddCommGroup V] [Module ℂ V] where
  X : Flags V
  M : Flag ℂ V
  bounded : Bounded M
  grade : ∀ k,Opposed X M k
namespace System
variable (H : System V) (s : Bool) (p : ℤ)

abbrev F := H.X.flag s p
def other (k : ℤ) := H.F (!s) (k+1-p) ⊓ H.M k
def complement := ⨆ k,H.other s p k
def upto (k : ℤ) := ⨆ j≤k,H.other s p j

theorem mono : Monotone (H.upto s p) := by
  intro i j t
  exact iSup_le fun k => iSup_le fun a => le_iSup₂_of_le k (a.trans t) le_rfl

theorem current (k : ℤ) : H.other s p k≤H.upto s p k := le_iSup₂_of_le k le_rfl le_rfl

theorem advance (k : ℤ) : H.upto s p k=H.other s p k ⊔ H.upto s p (k-1) := by
  refine le_antisymm (iSup_le fun i => iSup_le fun hi => ?_)
    (sup_le (H.current s p k) (H.mono s p (by omega)))
  by_cases t : i=k
  · rw [t]
    exact le_sup_left
  exact ((H.current s p i).trans (H.mono s p (by omega))).trans le_sup_right

theorem within (k : ℤ) : H.upto s p k≤H.M k :=
  iSup_le fun _ => iSup_le fun h => inf_le_right.trans (H.bounded.mono h)

theorem below (k : ℤ) : H.upto s p k≤H.complement s p :=
  iSup_le fun j => iSup_le fun _ => le_iSup (H.other s p) j

theorem stop {k : ℤ} (h : H.M k=⊤) : H.upto s p k=H.complement s p := by
  refine le_antisymm (H.below _ _ _) (iSup_le fun i => ?_)
  by_cases u : i≤k
  · exact (H.current _ _ i).trans (H.mono _ _ u)
  refine (le_inf (inf_le_left.trans (H.X.down _ (by omega))) (by rw [h];exact le_top)).trans (H.current _ _ k)

theorem separates (k : ℤ) : Disjoint (H.F s p) (H.upto s p k) := by
  obtain ⟨a,b⟩ := H.bounded.first
  have lo (j : ℤ) (t : j≤a) : H.upto s p j=⊥ := bot_unique ((H.within _ _ _).trans ((H.bounded.mono t).trans_eq b))
  induction k using Int.inductionOn' (b := a) with
  | zero => rw [lo _ le_rfl];exact disjoint_bot_right
  | pred _ h _ => rw [lo _ (by omega)];exact disjoint_bot_right
  | succ k _ ih =>
    refine Submodule.disjoint_def.mpr fun v x y => ?_
    have vM := H.within _ _ _ y
    rw [H.advance,add_sub_cancel_right] at y
    obtain ⟨w,u,z,t,rfl⟩ := Submodule.mem_sup.mp y
    have j := (H.grade (k+1)).disjoint s p (w+z) ⟨x,vM⟩ (-w) (Submodule.neg_mem _ u)
      (by simpa [add_comm] using H.within s p _ t)
    rw [add_sub_cancel_right] at j
    have m : w∈H.M k := by simpa using (H.M k).sub_mem j (H.within s p _ t)
    exact Submodule.disjoint_def.mp ih _ x ((H.upto s p k).add_mem
      (H.current _ _ _ ⟨H.X.down _ (by omega) u.1,m⟩) t)
end System


end SharpPeriods.MixedSubobjects
