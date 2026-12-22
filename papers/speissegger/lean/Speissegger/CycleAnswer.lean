module

public import Speissegger.CycleAnswer.Plane
public import Speissegger.CycleAnswer.Sphere
public import Speissegger.CycleAnswer.Common

@[expose] public section

/-! # One language for the scalar polynomial detectors and all field families -/

noncomputable section
open Set DulacOmin
namespace Speissegger

set_option autoImplicit false

theorem CycleQuestion.families {U : Set (ℝ → ℝ)} (hL : Interprets sourceAtoms (FamilyQuestion.expanded U)) :
    CycleQuestion.CoefficientFamilies (FamilyQuestion.expanded U) :=
  fun k => ⟨planar k,spherical k,plane_common hL k,sphere_common hL k⟩

theorem cycle_answer : CycleQuestion.Conjecture := by
  obtain ⟨d,hd,hf,hp⟩ := Question.simultaneous
  have hL : Interprets sourceAtoms (FamilyQuestion.expanded (Question.functions d)) :=
    Question.interprets hf (fun _ _ he => he)
  exact ⟨d,Named.allRelations sourceAtoms,hd,hp,Question.minimal hL,FamilyQuestion.families hL,
    CycleQuestion.families hL⟩

end Speissegger
