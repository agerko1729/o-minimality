module

public import Speissegger.CycleAnswer.Arcs

@[expose] public section

/-! # Definability of cycles and positive subsections of full circuits -/

noncomputable section
open Set DulacOmin
namespace Speissegger.CycleQuestion
open Question
open FamilyQuestion (names expanded)

set_option autoImplicit false

variable {U : Set (ℝ → ℝ)}

theorem plane_common (hL : Interprets sourceAtoms (expanded U)) (k : ℕ) :
    Common (expanded U) (plane k) univ FamilyQuestion.distance := by
  have h := Cycles.polynomial_detection (polynomial_family k) (polynomial_map k)
  have hp : pairs univ (plane k) = Cycles.pairs (plane k) univ univ := by
    ext ⟨a,x,y⟩
    simp only [pairs,Cycles.pairs,mem_ofPred_eq,mem_univ,true_and,Cycles.periodicWithin,orbit_iff,subset_univ]
  have hc : cycles univ (plane k) = Cycles.limits (plane k) univ univ := by
    ext ⟨a,x,y⟩
    simp only [cycles,Cycles.limits,mem_ofPred_eq,mem_univ,true_and,limit_iff,subset_univ]
  refine ⟨names (hp.symm ▸ h.periodic),names (hc.symm ▸ h.isolated),?_,?_⟩
  · obtain ⟨N,hN⟩ := h.bound
    refine ⟨N,fun a => ?_⟩
    have he : {C | LimitCycle univ (fun z => plane k (a,z)) C} =
        Cycles.isolatedOrbits (Frechet.field (plane k) a) univ := by
      ext C
      simp only [mem_ofPred_eq,limit_iff,Cycles.isolatedOrbits,subset_univ,and_true]
    rw [he]
    exact hN a (mem_univ _)
  intro g S hg hc _ hS
  have hr : Frechet.Reference univ g := ⟨hg.definable hL,fun a _ => hc a⟩
  rw [plane_arcs]
  exact names (h.oriented _ g S hr (hS.definable hL))

theorem sphere_common (hL : Interprets sourceAtoms (expanded U)) (k : ℕ) :
    Common (expanded U) (compactified k) sphere chord := by
  have h : SphereCycles.System (compactified k) univ := SphereCycles.poincare_system k
  have hp : pairs sphere (compactified k) = SphereCycles.pairs (compactified k) univ :=
    Set.ext fun _ => ⟨fun h => ⟨mem_univ _,h⟩,And.right⟩
  have hc : cycles sphere (compactified k) = SphereCycles.limits (compactified k) univ :=
    Set.ext fun _ => ⟨fun h => ⟨mem_univ _,h⟩,And.right⟩
  obtain ⟨N,hN⟩ := h.bound
  refine ⟨names (hp.symm ▸ h.periodic),names (hc.symm ▸ h.isolated),
    ⟨N,fun a => hN a (mem_univ _)⟩,?_⟩
  intro g S hg hc hs hS
  have hr : SphereCycles.Reference univ g := ⟨hg.definable hL,fun a _ => hc a,fun a _ => hs a⟩
  rw [sphere_arcs]
  exact names (h.oriented hr (hS.definable hL))

end Speissegger.CycleQuestion
