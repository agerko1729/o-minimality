module

public import PeriodKashiwaraWeights.Theorem

@[expose] public section

/-!
# Decomposing a pure subquotient of a mixed Hodge structure by types
-/

noncomputable section

namespace SharpPeriods.KashiwaraPrimitive

open Function Set Module
open MixedSubobjects (System Maps ofMixed)
open DeligneGeometry (Mixed)
open scoped Classical ComplexOrder
set_option autoImplicit false
variable {V : Type} [AddCommGroup V] [Module ℂ V] (H : System V) (A B : Submodule ℂ V)
  (c : ℤ) (N : End ℂ V) (j : ℕ)


/-- In K/D, use the images of both Hodge flags induced on K. -/
def cut (K D : Submodule ℂ V) (s : Bool) (p : ℤ) := H.F s p⊓K ⊔ D
def types (K D : Submodule ℂ V) (k p : ℤ) := cut H K D false p ⊓ cut H K D true (k-p)

variable {H} {K D : Submodule ℂ V} {k : ℤ} (t : D≤K)
include t in
theorem contained (p : ℤ) : types H K D k p≤K :=
  inf_le_left.trans (sup_le inf_le_right t)

theorem lower (p : ℤ) : D≤types H K D k p := le_inf le_sup_right le_sup_right

variable (u : H.Sub K) (m : K≤H.M k) (b : K⊓H.M (k-1)≤D)
include u m b t

omit t in
theorem step (p : ℤ) : cut H K D false p≤cut H K D false (p+1)⊔types H K D k p := by
  refine sup_le ?_ ((lower _).trans le_sup_right)
  rintro x ⟨e,f⟩
  obtain ⟨_,z,r,hr,d⟩ := Submodule.mem_sup.mp ((u k).spans false (p+1) ⟨f,m f⟩)
  obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp z
  rw [show k+1-(p+1)=k-p by omega] at hw
  have y : x-v=w+r := by rw [← d];abel
  have a : v∈H.F false p := H.X.down false (le_add_of_nonneg_right zero_le_one) hv.1
  refine Submodule.mem_sup.mpr ⟨v,Submodule.mem_sup_left ⟨hv.1,hv.2.1⟩,x-v,⟨?_,?_⟩,by abel⟩
  · exact Submodule.mem_sup_left ⟨(H.F _ _).sub_mem e a,K.sub_mem f hv.2.1⟩
  rw [y]
  exact Submodule.add_mem_sup ⟨hw.1,hw.2.1⟩ (b hr)

theorem span (a : H.X.Finite) : (⨆ p,types H K D k p)=K := by
  refine le_antisymm (iSup_le (contained t)) ?_
  obtain ⟨⟨x,z⟩,⟨y,w⟩⟩ := a false
  let R := ⨆ p,types H K D k p
  have v : D≤R := (lower 0).trans (le_iSup _ 0)
  have base (n : ℤ) (hn : y≤n) : cut H K D false n≤R := by
    unfold cut
    rw [show H.F false n=⊥ from bot_unique ((H.X.down _ hn).trans_eq w),bot_inf_eq,bot_sup_eq]
    exact v
  have e (p : ℤ) : cut H K D false p≤R := by
    induction p using Int.inductionOn' (b:=y) with
    | zero => exact base _ le_rfl
    | succ i j _ => exact base _ (by omega)
    | pred i _ ih =>
      apply (step u m b _).trans
      rw [sub_add_cancel]
      exact sup_le ih (le_iSup _ _)
  have q := e x
  unfold cut at q
  rw [show H.F false x=⊤ from z,top_inf_eq,sup_eq_left.mpr t] at q
  exact q


end SharpPeriods.KashiwaraPrimitive
