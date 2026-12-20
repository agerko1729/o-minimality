module

public import PeriodMixedSubobjects.Invariance

@[expose] public section

/-!
# Morphisms of arbitrary Tate degree act strictly on all Hodge steps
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



structure Maps (H : System V) (J : System E) (f : V →ₗ[ℂ] E) (t : ℤ) : Prop where
  weight : ∀ k,MapsTo f (H.M k) (J.M (k-2*t))
  hodge : ∀ s p,MapsTo f (H.F s p) (J.F s (p-t))

namespace Maps
variable {H : System V} {J : System E} {f : V →ₗ[ℂ] E} {t : ℤ} (h : Maps H J f t) (s : Bool) (p : ℤ)
include h

theorem other : H.complement s p≤(J.complement s (p-t)).comap f := by
  refine iSup_le fun k _ u => ?_
  apply le_iSup (J.other s (p-t)) (k-2*t)
  unfold System.other
  rw [show k-2*t+1-(p-t)=k+1-p-t by omega]
  exact ⟨h.hodge _ _ u.1,h.weight _ u.2⟩

theorem natural (x : V) : f (H.project s p x)=J.project s (p-t) (f x) := by
  have j : x∈H.F s p⊔H.complement s p := by rw [(H.complete s p).sup_eq_top];trivial
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp j
  rw [map_add,H.fixed s p hx,H.zero s p hy,add_zero,map_add,map_add,J.fixed _ _ (h.hodge s p hx),
    J.zero _ _ (h.other s p hy),add_zero]

theorem map {U : Submodule ℂ V} (u : H.Sub U) : J.Sub (U.map f) := by
  refine (J.sub_iff _).mpr ?_
  rintro s p _ ⟨x,hx,rfl⟩
  refine ⟨H.project s (p+t) x,u.keeps _ _ hx,?_⟩
  rw [h.natural,add_sub_cancel_right]

theorem comap {A : Submodule ℂ E} (a : J.Sub A) : H.Sub (A.comap f) := by
  refine (H.sub_iff _).mpr fun s p x hx => ?_
  change f (H.project s p x)∈A
  rw [h.natural]
  exact a.keeps _ _ hx

theorem strict {U : Submodule ℂ V} (u : H.Sub U) :
    (H.F s p⊓U).map f=J.F s (p-t)⊓U.map f := by
  apply le_antisymm
  · rintro _ ⟨x,⟨y,z⟩,rfl⟩
    exact ⟨h.hodge s p y,x,z,rfl⟩
  rintro _ ⟨y,x,z,rfl⟩
  exact ⟨H.project s p x,⟨H.projected _ _ _,u.keeps _ _ z⟩,(h.natural _ _ _).trans (J.fixed _ _ y)⟩

theorem range : J.Sub f.range := by simpa using h.map H.top
theorem kernel : H.Sub f.ker := by simpa using h.comap J.bot
end Maps


end SharpPeriods.MixedSubobjects
