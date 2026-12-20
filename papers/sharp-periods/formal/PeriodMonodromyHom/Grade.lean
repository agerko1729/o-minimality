module

public import PeriodMonodromyHom.Polarized

@[expose] public section

/-!
# Kernels and images on graded frames of a strict filtered map
-/

noncomputable section

namespace SharpPeriods.MonodromyHom

open Set Function Module
open scoped Classical
set_option autoImplicit false
variable {V U E : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup E] [Module ℂ E]

open SchmidCoordinates (Frame)
open Hodge (Vec)
variable {A B : Submodule ℂ V} {C D : Submodule ℂ U} {a b : ℕ}
  (Z : Frame A B a) (Y : Frame C D b) (f : V →ₗ[ℂ] U)
abbrev grade := Y.q.comp (f.comp Z.s)
def Pairing := MapsTo f A C ∧ MapsTo f B D

theorem matches_grade (s : Pairing (A:=A) (B:=B) (C:=C) (D:=D) f) {x : V} (t : x∈B) :
    grade Z Y f (Z.q x)=Y.q (f x) := by
  have r := Y.kills (s.1 (Z.residue t))
  rw [map_sub,map_sub,sub_eq_zero] at r
  exact r.symm

theorem kernel (s : Pairing (A:=A) (B:=B) (C:=C) (D:=D) f) (k : A.map f=C⊓f.range) :
    (grade Z Y f).ker=Z.layer f.ker := by
  apply le_antisymm
  · intro x h
    have v : f (Z.s x)∈C⊓f.range := ⟨(Y.ker _ (s.2 (Z.mem _))).mp h,_,rfl⟩
    rw [←k] at v
    obtain ⟨y,q,w⟩ := v
    refine ⟨Z.s x-y,⟨B.sub_mem (Z.mem _) (Z.le q),?_⟩,?_⟩
    · change f (Z.s x-y)=0;rw [map_sub,w,sub_self]
    rw [map_sub,Z.right,Z.kills q,sub_zero]
  rintro _ ⟨x,⟨v,t⟩,rfl⟩
  change grade Z Y f (Z.q x)=0
  rw [matches_grade Z Y f s v,show f x=0 from t,map_zero]

theorem image (s : Pairing (A:=A) (B:=B) (C:=C) (D:=D) f) (k : B.map f=D⊓f.range) :
    (grade Z Y f).range=Y.layer f.range := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact ⟨_,⟨s.2 (Z.mem x),_,rfl⟩,rfl⟩
  rintro _ ⟨y,t,rfl⟩
  rw [←k] at t
  obtain ⟨x,u,rfl⟩ := t
  exact ⟨_,matches_grade Z Y f s u⟩

def Induces (g : V ≃ₗ[ℂ] V) (q : Vec a ≃ₗ[ℂ] Vec a) :=
  MapsTo g B B ∧ ∀x∈B,Z.q (g x)=q (Z.q x)


end SharpPeriods.MonodromyHom
