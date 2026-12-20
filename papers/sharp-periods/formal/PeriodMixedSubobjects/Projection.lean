module

public import PeriodMixedSubobjects.Opposite

@[expose] public section

/-!
# Functorial Hodge projections preserving all substructures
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


namespace System
variable (H : System V) (s : Bool) (p : ℤ)

def Sub (A : Submodule ℂ V) := ∀ k,Opposed H.X (KashiwaraLimit.restrict H.M A) k

theorem top : H.Sub ⊤ := by
  have t : KashiwaraLimit.restrict H.M ⊤=H.M := funext fun _ => top_inf_eq _
  unfold Sub
  rw [t]
  exact H.grade

theorem split_sub {A : Submodule ℂ V} (t : H.Sub A) (k : ℤ) :
    A⊓H.M k≤(H.F s p ⊓ (A⊓H.M k)) ⊔ (A⊓H.upto s p k) := by
  obtain ⟨a,b⟩ := H.bounded.first
  have lo (j : ℤ) (h : j≤a) : H.M j=⊥ := bot_unique ((H.bounded.mono h).trans_eq b)
  induction k using Int.inductionOn' (b := a) with
  | zero => simp [b]
  | pred k h _ => rw [lo _ (by omega),inf_bot_eq];exact bot_le
  | succ k _ ih =>
    have h := (t (k+1)).spans s p
    simp only [KashiwaraLimit.restrict,add_sub_cancel_right] at h
    refine h.trans (sup_le (sup_le le_sup_left ?_) (ih.trans ?_))
    · exact fun _ v => Submodule.mem_sup_right ⟨v.2.1,H.current _ _ _ ⟨v.1,v.2.2⟩⟩
    exact sup_le_sup (inf_le_inf_left _ (inf_le_inf_left _ (H.bounded.mono (by omega))))
      (inf_le_inf_left _ (H.mono _ _ (by omega)))

theorem complete : IsCompl (H.F s p) (H.complement s p) := by
  obtain ⟨k,h⟩ := H.bounded.last
  have t := H.split_sub s p H.top k
  rw [h,inf_top_eq,inf_top_eq,top_inf_eq] at t
  rw [← H.stop _ _ h]
  exact ⟨H.separates _ _ _,codisjoint_iff.mpr (top_unique t)⟩

def project := (H.F s p).projection _ (H.complete s p)

theorem fixed {v : V} (h : v∈H.F s p) : H.project s p v=v := Submodule.projection_apply_of_mem_left _ h

theorem zero {v : V} (h : v∈H.complement s p) : H.project s p v=0 := Submodule.projection_apply_of_mem_right _ h

theorem projected (v : V) : H.project s p v∈H.F s p := ((H.F s p).projectionOnto _ (H.complete s p) v).property

theorem keep {A : Submodule ℂ V} (a : H.Sub A) (k : ℤ) {v : V} (t : v∈A⊓H.M k) :
    H.project s p v∈A⊓H.M k ∧ v-H.project s p v∈A⊓H.upto s p k := by
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp (H.split_sub s p a k t)
  rw [map_add,H.fixed _ _ hx.1,H.zero _ _ (H.below _ _ _ hy.2),add_zero,add_sub_cancel_left]
  exact ⟨hx.2,hy⟩

theorem weight {k : ℤ} {v : V} (t : v∈H.M k) : H.project s p v∈H.M k :=
  (H.keep s p H.top _ ⟨trivial,t⟩).1.2

theorem same {k : ℤ} {v : V} (t : v∈H.F s p ⊔ H.M k) : v-H.project s p v∈H.M k := by
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp t
  rw [map_add,H.fixed s p hx,add_sub_add_left_eq_sub]
  exact (H.M k).sub_mem hy (H.weight s p hy)
end System


end SharpPeriods.MixedSubobjects
