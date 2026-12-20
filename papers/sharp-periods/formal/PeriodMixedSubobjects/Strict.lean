module

public import PeriodMixedSubobjects.Retraction

@[expose] public section

/-!
# Strict compatibility of subobjects, Hodge steps, weights and morphisms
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



variable {H : System V} {J : System E} {f : V →ₗ[ℂ] E} {t : ℤ} (h : Maps H J f t)
  (u : H.X.Finite) {A B : Submodule ℂ V} (a : H.Sub A) (b : H.Sub B)
include u a

include h in
theorem Maps.filtered (k : ℤ) : (H.M k⊓A).map f=J.M (k-2*t)⊓A.map f := by
  apply le_antisymm
  · rintro _ ⟨x,⟨y,z⟩,rfl⟩
    exact ⟨h.weight k y,x,z,rfl⟩
  rintro _ ⟨y,x,z,rfl⟩
  obtain ⟨S,p,r⟩ := H.retraction u k
  exact ⟨S x,⟨r _,p.stable _ a z⟩,p.image h _ y⟩

include h in
theorem Maps.joint (k : ℤ) (s : Bool) (p : ℤ) :
    (H.F s p⊓(H.M k⊓A)).map f=J.F s (p-t)⊓(J.M (k-2*t)⊓A.map f) := by
  rw [h.strict s p ((H.weight_sub k).inf a),h.filtered u a]

include b
theorem System.Sub.distrib_weight (k : ℤ) : H.M k⊓(A⊔B)=(H.M k⊓A)⊔(H.M k⊓B) := by
  refine le_antisymm ?_ (sup_le (inf_le_inf_left _ le_sup_left) (inf_le_inf_left _ le_sup_right))
  obtain ⟨S,q,t⟩ := H.retraction u k
  rintro x ⟨hx,w⟩
  rw [← q.fixed _ hx]
  obtain ⟨y,e,z,j,rfl⟩ := Submodule.mem_sup.mp w
  rw [map_add]
  exact Submodule.add_mem_sup ⟨t _,q.stable _ a e⟩ ⟨t _,q.stable _ b j⟩

theorem System.Sub.distrib_joint (k : ℤ) (s : Bool) (p : ℤ) :
    H.F s p⊓(H.M k⊓(A⊔B))=(H.F s p⊓(H.M k⊓A))⊔(H.F s p⊓(H.M k⊓B)) := by
  rw [a.distrib_weight u b,((H.weight_sub k).inf a).distrib s p ((H.weight_sub k).inf b)]


end SharpPeriods.MixedSubobjects
