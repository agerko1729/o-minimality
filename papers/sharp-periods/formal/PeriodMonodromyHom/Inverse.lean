module

public import PeriodMonodromyHom.Unipotent

@[expose] public section

/-!
# Constructing an equivariant partial inverse from a split kernel and image
-/

noncomputable section

namespace SharpPeriods.MonodromyHom

open Set Function Module
open scoped Classical
set_option autoImplicit false
variable {V U E : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup E] [Module ℂ E]

variable (g : V ≃ₗ[ℂ] V) (h : U ≃ₗ[ℂ] U)
def Split (A : Submodule ℂ V) := ∃C : Submodule ℂ V,IsCompl A C ∧ MapsTo g C C
def Inverse (f : V →ₗ[ℂ] U) := ∃r : U →ₗ[ℂ] V,Fixed h g r ∧ ∀x,f (r (f x))=f x

variable {g h} {f : V →ₗ[ℂ] U}
theorem inverse (a : Fixed g h f) (c : Split g f.ker) (d : Split h f.range) : Inverse g h f := by
  obtain ⟨A,j,m⟩ := c
  obtain ⟨B,k,n⟩ := d
  let b := f.rangeRestrict.comp A.subtype
  have w : Injective b := by
    apply LinearMap.ker_eq_bot.mp
    apply le_bot_iff.mp
    intro x s
    have t : x.val∈f.ker := congrArg Subtype.val s
    exact Subtype.ext (j.disjoint.le_bot ⟨t,x.prop⟩)
  have v : Surjective b := by
    rintro ⟨_,x,rfl⟩
    have c := Submodule.sub_projection_mem j x
    refine ⟨⟨_,c⟩,Subtype.ext ?_⟩
    change f (x-_)=f x
    rw [map_sub,show f (f.ker.projection _ j x)=0 from Submodule.projection_apply_mem j x,sub_zero]
  let e := LinearEquiv.ofBijective b ⟨w,v⟩
  let p := f.range.projection B k
  let u := e.symm.toLinearMap.comp (f.range.projectionOnto B k)
  let r := A.subtype.comp u
  have t (y) : f (r y)=p y := congrArg Subtype.val (e.apply_symm_apply _)
  have z (y) (s : y∈f.range) : p (h y)=h y := by
    obtain ⟨x,rfl⟩ := s
    exact Submodule.projection_apply_left k ⟨_,g x,a x⟩
  have o (y) : p (h y)=h (p y) := by
    have s : p (h (y-p y))=0 := Submodule.projection_apply_right k ⟨_,n (Submodule.sub_projection_mem k y)⟩
    rwa [map_sub,map_sub,z _ (Submodule.projection_apply_mem k y),sub_eq_zero] at s
  refine ⟨r,fun y => ?_,fun x => (t _).trans (Submodule.projection_apply_left k ⟨_,x,rfl⟩)⟩
  have s : b (u (h y))=b ⟨g (r y),m (u y).prop⟩ := by
    apply Subtype.ext
    change f (r (h y))=f (g (r y))
    rw [t,o,a,t]
  exact congrArg Subtype.val (w s)


end SharpPeriods.MonodromyHom
