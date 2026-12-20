module

public import PeriodAnalyticDR.Evaluation

@[expose] public section

/-!
# Recovering an analytic section from a zero-form
-/

noncomputable section

open Set Filter CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped Classical Topology

namespace SharpPeriods.AnalyticDR

open AlgebraicGeometry AlgebraicBundle HodgeComparison HodgeSheaf
open Hodge (Vec)
open scoped AlgebraicGeometry Schemes

variable {X : Schemes.Space} {M : X.left.Modules} {F : Connection M}


variable {x : Points X} {ω : Forms F 0}

/-- A degree zero form comes locally from a genuine holomorphic
section. This does not yet require a choice of bundle chart. -/
theorem origin (h : LocalForm F 0 x ω) :
    ∃ s ∈ (analytic F).atPoint x, ∀ᶠ y in 𝓝 x, sectionForm F s y = ω y := by
  induction h with
  | zero => exact ⟨0, Submodule.zero_mem _, .of_forall (congrFun (map_zero (sectionForm F)))⟩
  | add _ _ a b =>
    obtain ⟨s, hs, e⟩ := a
    obtain ⟨t, ht, f⟩ := b
    refine ⟨s+t, Submodule.add_mem _ hs ht, ?_⟩
    rw [map_add]
    exact (e.and f).mono fun _ h => congrArg₂ (· + ·) h.1 h.2
  | smul c _ a =>
    obtain ⟨s, hs, e⟩ := a
    refine ⟨c • s, Submodule.smul_mem _ _ hs, ?_⟩
    rw [map_smul]
    exact e.mono fun _ h => congrArg (fun v => c • v) h
  | congr _ e a =>
    obtain ⟨s, hs, f⟩ := a
    exact ⟨s, hs, (f.and e).mono fun _ h => h.1.trans h.2⟩
  | term e h =>
    exact ⟨e.zeroSection, e.zero_analytic h.self_of_nhds, .of_forall (congrFun e.zero_form)⟩

variable [Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]

/-- These sections agree on overlaps by faithful evaluation on
horizontal covectors. -/
theorem recover {U : Opens (Points X)} (t : (omega F 0).sections U) :
    ∃ s : (analytic F).sections U, sectionForm F s.val = t.val := by
  have hp (x : Points X) : ∃ v, scalar F x v = t.val x := by
    by_cases hx : x ∈ U
    · obtain ⟨s, _, e⟩ := origin (t.property.1 _ hx)
      exact ⟨s x, e.self_of_nhds⟩
    · exact ⟨0, (map_zero _).trans (t.property.2 _ hx).symm⟩
  choose s hs using hp
  have k : s ∈ (analytic F).sections U := by
    constructor
    · intro x hx
      obtain ⟨w, hw, e⟩ := origin (t.property.1 x hx)
      exact (analytic F).congr hw (e.mono fun y h => scalar_injective F y (h.trans (hs y).symm))
    · intro x hx
      exact scalar_injective F x ((hs x).trans ((t.property.2 _ hx).trans (map_zero _).symm))
  exact ⟨⟨s, k⟩, funext hs⟩

end SharpPeriods.AnalyticDR
