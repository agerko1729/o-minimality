module

public import Speissegger.Answer
public import Speissegger.FamilyAnswer.Graphs
public import Speissegger.Subanalytic.Uniform
public import Speissegger.COne.SphereReturns

/-! # Joint first-order definability in one o-minimal real field -/

@[expose] public section
noncomputable section
open Set DulacOmin

namespace Speissegger.FamilyQuestion
open Question

set_option autoImplicit false

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {U : Set (ℝ → ℝ)}

theorem plane_returns (hL : Interprets sourceAtoms (expanded U))
    (V : A × Plane → Plane) (D : Set (A × Plane))
    (h : Given restrictedField (graph D V)) (hr : Planar D V) :
    FirstReturns (expanded U) D V univ := by
  intro W H hW hH _ hc hd
  apply both
  rw [plane_graph]
  exact Subanalytic.Phase.coverage.marks_on h.global hr
    (hW.definable hL) (hH.definable hL) hc hd

theorem sphere_returns (hL : Interprets sourceAtoms (expanded U))
    (V : A × Space → Space) (D : Set (A × Space))
    (h : Given restrictedField (graph D V)) (hr : Spherical D V) :
    FirstReturns (expanded U) D V sphere := by
  intro W H hW hH hs hc hd
  apply both
  rw [sphere_graph]
  exact COne.Spherical.marks_on Subanalytic.Phase.coverage h.global ⟨hr.1,hr.2.1,hr.2.2⟩
    (hW.definable hL) (hH.definable hL) hs hc hd

theorem families (hL : Interprets sourceAtoms (expanded U)) : Families (expanded U) := by
  refine ⟨?_,fun k => ⟨polynomial_returns hL k,?_⟩⟩
  · intro A _ _ _
    exact ⟨plane_returns hL,sphere_returns hL,fun _ _ _ => local_analytic hL⟩
  intro a γ hg hc hx hy
  apply local_analytic hL hg hc _ hx hy
  intro s _
  rw [polynomial_eq]
  exact analytic_coefficientField k _ (mem_univ _)

end Speissegger.FamilyQuestion

namespace Speissegger

set_option autoImplicit false

theorem family_answer : FamilyQuestion.Conjecture := by
  obtain ⟨d,hd,hf,hp⟩ := Question.simultaneous
  have hL : Interprets sourceAtoms (FamilyQuestion.expanded (Question.functions d)) :=
    Question.interprets hf (fun _ _ he => he)
  exact ⟨d,Named.allRelations sourceAtoms,hd,hp,Question.minimal hL,FamilyQuestion.families hL⟩

end Speissegger
