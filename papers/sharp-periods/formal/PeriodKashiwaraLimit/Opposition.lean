module

public import PeriodKashiwaraLimit.Compatibility

@[expose] public section

/-!
# The monodromy grades of the entire extension are opposed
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

theorem spans (k : ℤ) (s : Bool) (p : ℤ) :
    restrict M U k ≤ (X.flag s p ⊓ restrict M U k) ⊔
      (X.flag (!s) (k+1-p) ⊓ restrict M U k) ⊔ restrict M U (k-1) := by
  let Z := X.flag s p ⊓ restrict M U k ⊔ X.flag (!s) (k+1-p) ⊓ restrict M U k ⊔ restrict M U (k-1)
  have z : Z ≤ restrict M U k :=
    sup_le (sup_le inf_le_right inf_le_right) (inf_le_inf_left _ (h.mono (by omega)))
  have upper : grade M L U k≤L ⊔ Z := by
    have t := (h.upper k).spans s p
    rw [h.intersection,h.intersection] at t
    simpa only [grade,Z,sup_assoc,sup_left_comm,sup_idem,sup_left_idem] using t
  have lower : restrict M L k≤Z := by
    have t (i) : restrict M L i≤restrict M U i := inf_le_inf_right _ h.nested
    exact ((h.lower k).spans s p).trans
      (sup_le_sup (sup_le_sup (inf_le_inf_left _ (t k)) (inf_le_inf_left _ (t k))) (t (k-1)))
  intro x hx
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp (upper (Submodule.mem_sup_right hx))
  apply Z.add_mem _ hv
  apply lower
  refine ⟨hu,?_⟩
  rw [← add_sub_cancel_right u v]
  exact (M k).sub_mem hx.2 (z hv).2

theorem opposed (k : ℤ) : Opposed X (restrict M U) k := by
  refine ⟨h.spans k,fun s p x hx y hy e => ?_⟩
  have fx : x∈(flags X L U).flag s p := Submodule.mem_sup_right ⟨hx.2.1,hx.1⟩
  have fy : y∈(flags X L U).flag (!s) (k+1-p) := Submodule.mem_sup_right ⟨hy.2.1,hy.1⟩
  have a := (h.upper k).disjoint s p x ⟨fx,Submodule.mem_sup_right hx.2⟩ y
    ⟨fy,Submodule.mem_sup_right hy.2⟩ (Submodule.mem_sup_right e)
  have b : y∈grade M L U (k-1) := by
    rw [← add_sub_cancel_left x y]
    exact (grade M L U _).sub_mem (Submodule.mem_sup_right e) a
  obtain ⟨v,hv,g⟩ := h.lifts (k-1) s p x ⟨fx,a⟩
  obtain ⟨w,hw,f⟩ := h.lifts (k-1) (!s) (k+1-p) y ⟨fy,b⟩
  have i : M (k-1)≤M k := h.mono (by omega)
  have n := (h.lower k).disjoint s p (x-v) ⟨(X.flag _ _).sub_mem hx.1 hv.1,g,(M _).sub_mem hx.2.2 (i hv.2.2)⟩
    (y-w) ⟨(X.flag _ _).sub_mem hy.1 hw.1,f,(M _).sub_mem hy.2.2 (i hw.2.2)⟩
    ⟨L.add_mem g f,by rw [show x-v+(y-w)=x+y-(v+w) by abel];exact (M _).sub_mem e.2 ((M _).add_mem hv.2.2 hw.2.2)⟩
  refine ⟨hx.2.1,?_⟩
  rw [← sub_add_cancel x v]
  exact (M _).add_mem n.2 hv.2.2
end Layer


end SharpPeriods.KashiwaraLimit
