module

public import Speissegger.Answer.Band
public import Speissegger.AnswerCourse

/-!
# Cylindrical cells and the course formulation

Graphs and vertical intervals have the topology of a line. Open
bands have the topology of a plane, even with an infinite bound.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Question
set_option autoImplicit false


variable {I : Set ℝ} {f : ℝ → ℝ}

def graphHomeo (h : ContinuousOn f I) : I ≃ₜ graph I f where
  toFun x := ⟨(x.val,f x.val),x.property,rfl⟩
  invFun z := ⟨z.val.1,z.property.1⟩
  left_inv _ := rfl
  right_inv z := Subtype.ext (Prod.ext rfl z.property.2)
  continuous_toFun := (continuous_subtype_val.prodMk h.domRestrict).subtype_mk _
  continuous_invFun := continuous_subtype_val.fst.subtype_mk _

def verticalHomeo (p : ℝ) (I : Set ℝ) : I ≃ₜ ({p} ×ˢ I : Set Plane) where
  toFun x := ⟨(p,x.val),rfl,x.property⟩
  invFun z := ⟨z.val.2,z.property.2⟩
  left_inv _ := rfl
  right_inv z := Subtype.ext (Prod.ext (mem_singleton_iff.mp z.property.1).symm rfl)
  continuous_toFun := (continuous_const.prodMk continuous_subtype_val).subtype_mk _
  continuous_invFun := continuous_subtype_val.snd.subtype_mk _

theorem Cylindrical.homeo {A : Set Plane} (h : Cylindrical A) :
    Nonempty (Plane ≃ₜ A) ∨ Nonempty (ℝ ≃ₜ A) := by
  cases h with
  | graph hi hc =>
    obtain ⟨e⟩ := hi.homeo
    exact .inr ⟨e.trans (graphHomeo hc)⟩
  | vertical p hi =>
    obtain ⟨e⟩ := hi.homeo
    exact .inr ⟨e.trans (verticalHomeo p _)⟩
  | band hi ha hb hne =>
    obtain ⟨e⟩ := hi.homeo
    exact .inl ⟨(e.prodCongr (Homeomorph.refl ℝ)).trans (Interval.bandHomeo ha hb hne)⟩

end Speissegger.Question

namespace Speissegger
set_option autoImplicit false

theorem cylindrical_identification : Question.Cylinders := by
  refine ⟨fun _ h => h.homeo,fun _ _ _ ht hg hc => ⟨ht,hg,fun A hA => ?_⟩⟩
  obtain ⟨hd,hj,hk,hs⟩ := hc A hA
  exact ⟨hd,hj,hk.homeo,hs⟩

theorem course_identification : Question.CourseIdentification :=
  ⟨course_2022,leaf_identification,signed_identification,orientation_identification,
    composition_identification,adapted_identification,cylindrical_identification⟩

end Speissegger
