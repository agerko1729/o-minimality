module

public import PeriodSchmidCoordinates.Basis
public import PeriodHodgeSystem.Quotients

@[expose] public section

/-!
# Coordinates for any filtered subquotient
-/

noncomputable section

namespace SharpPeriods.SchmidCoordinates

open Set Function Module Matrix
open Exponential (Mat)
open Hodge (Vec)
open SchmidScale (weight)
open scoped Classical
set_option autoImplicit false

variable {V : Type} [AddCommGroup V] [Module ℂ V] {r : ℕ}
  {L U : Submodule ℂ V} {M : ℤ → Submodule ℂ V}


structure Frame (L U : Submodule ℂ V) (r : ℕ) where
  le : L ≤ U
  q : V →ₗ[ℂ] Vec r
  s : Vec r →ₗ[ℂ] V
  mem : ∀ x,s x∈U
  right : ∀ x,q (s x)=x
  ker : ∀ v∈U,q v=0 ↔ v∈L

def grade (L U X : Submodule ℂ V) := L ⊔ (U⊓X)

namespace Frame
variable (B : Frame L U r)
def layer (X : Submodule ℂ V) := (U⊓X).map B.q

theorem kills {x : V} (h : x∈L) : B.q x=0 := (B.ker _ (B.le h)).mpr h

theorem residue {x : V} (h : x∈U) : x-B.s (B.q x)∈L :=
  (B.ker _ (U.sub_mem h (B.mem _))).mp (by rw [map_sub,B.right,sub_self])

theorem adapted : Hodge.Adapted L U B.s :=
  ⟨B.mem,fun x t => (B.right x).symm.trans (B.kills t),fun _ h => ⟨_,B.residue h⟩⟩

include B in
theorem upper (X : Submodule ℂ V) : grade L U X≤U := sup_le B.le inf_le_left

theorem test {X : Submodule ℂ V} {v : V} (h : v∈U) : v∈grade L U X ↔ B.q v∈B.layer X := by
  constructor
  · intro a
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp a
    rw [map_add,B.kills hx,zero_add]
    exact ⟨y,hy,rfl⟩
  rintro ⟨x,hx,t⟩
  have n : v-x∈L := (B.ker _ (U.sub_mem h hx.1)).mp (by rw [map_sub,t,sub_self])
  simpa [grade] using Submodule.add_mem_sup n hx

theorem mod_low {X : Submodule ℂ V} {v : V} (h : v∈U) : v∈L⊔X ↔ B.q v∈B.layer X := by
  rw [← B.test h,grade,inf_comm U X,← sup_inf_assoc_of_le _ B.le]
  exact ⟨fun t => ⟨t,h⟩,fun t => t.1⟩

theorem section_iff (X : Submodule ℂ V) (x : Vec r) : B.s x∈grade L U X ↔ x∈B.layer X := by
  rw [B.test (B.mem x),B.right]

theorem first : B.layer ⊥=⊥ := by simp [layer]
theorem last : B.layer ⊤=⊤ := by
  apply top_unique
  exact fun x _ => ⟨B.s x,⟨B.mem x,trivial⟩,B.right x⟩

theorem lift_pair {X Y A D : Submodule ℂ V} (j : SchmidScale.Pair (B.layer X) (B.layer Y) (B.layer A) (B.layer D)) :
    SchmidScale.Pair (grade L U X) (grade L U Y) (grade L U A) (grade L U D) := by
  constructor
  · intro v hv
    have t := B.upper _ hv
    obtain ⟨w,hw,z,hz,h⟩ := Submodule.mem_sup.mp (j.spans ((B.test t).mp hv))
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hw
    have u : v-(B.s x+B.s y)∈grade L U A := by
      apply (B.test (U.sub_mem t (U.add_mem (B.mem _) (B.mem _)))).mpr
      rwa [map_sub,map_add,B.right,B.right,← h,add_sub_cancel_left]
    refine Submodule.mem_sup.mpr ⟨B.s x+B.s y,Submodule.add_mem_sup ?_ ?_,_,u,by abel⟩
    · exact ⟨(B.section_iff _ _).mpr hx.1,(B.section_iff _ _).mpr hx.2⟩
    exact ⟨(B.section_iff _ _).mpr hy.1,(B.section_iff _ _).mpr hy.2⟩
  intro x hx y hy t
  have a := B.upper _ hx.2
  have b := B.upper _ hy.2
  exact (B.test a).mpr (j.disjoint _ ⟨(B.test a).mp hx.1,(B.test a).mp hx.2⟩
    _ ⟨(B.test b).mp hy.1,(B.test b).mp hy.2⟩ (by rw [← map_add];exact (B.test (U.add_mem a b)).mp t))
end Frame


end SharpPeriods.SchmidCoordinates
