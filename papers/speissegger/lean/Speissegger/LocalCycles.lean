module

public import Speissegger.LocalCycles.Plane
public import Speissegger.LocalCycles.Sphere
public import Speissegger.CycleAnswer

@[expose] public section

/-! # Localized detection in the common o-minimal expansion -/

noncomputable section
open Set DulacOmin
namespace Speissegger

set_option autoImplicit false

theorem LocalCycles.families {U : Set (ℝ → ℝ)} (hL : Interprets sourceAtoms (FamilyQuestion.expanded U)) :
    LocalCycles.Families (FamilyQuestion.expanded U) := by
  intro k
  constructor
  · obtain ⟨m,W,hW,hc⟩ := CycleQuestion.planar (U := U) k
    exact ⟨m,W,fun i => ⟨hW i,(plane_view k).tests hL (hW i)⟩,hc⟩
  obtain ⟨F,m,W,hF,hW,hc⟩ := CycleQuestion.spherical (U := U) k
  have h : SphereCycles.System (CycleQuestion.compactified k) univ := SphereCycles.poincare_system k
  exact ⟨F,m,W,hF,fun n hn i => ⟨hW n hn i,(sphere_view h (hF hn)).tests hL (hW n hn i)⟩,hc⟩

theorem local_cycle_answer : LocalCycles.Conjecture := by
  obtain ⟨d,hd,hf,hp⟩ := Question.simultaneous
  have hL : Interprets sourceAtoms (FamilyQuestion.expanded (Question.functions d)) :=
    Question.interprets hf (fun _ _ he => he)
  exact ⟨d,Named.allRelations sourceAtoms,hd,hp,Question.minimal hL,FamilyQuestion.families hL,
    CycleQuestion.families hL,LocalCycles.families hL⟩

end Speissegger
