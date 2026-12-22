module

public import Speissegger.Logarithm.Question
public import Speissegger.Logarithm.Image
public import Speissegger.Logarithm.RealGerm

/-! # Almost regularity can be tested by the complex expansion alone -/

@[expose] public section
noncomputable section
namespace Speissegger
open Question

set_option autoImplicit false

theorem Question.Expansion.almostRegular {f : ℝ → ℝ} {C : ℝ} {G : ℂ → ℂ} {s : DulacSeries}
    (h : Expansion f C G s) : AlmostRegular f := by
  obtain ⟨ε,hε,ha,hr,ht⟩ := h.real_germ
  obtain ⟨D,_,_,hd,hg⟩ := h.shrink
  exact ⟨ε,hε,1,zero_lt_one,ha,hr,ht,D,G,s,hd,hg⟩

theorem expansion_criterion : Question.ExpansionCriterion := by
  refine ⟨fun _ _ _ _ h => h.shrink, fun f => ?_⟩
  constructor
  · rintro ⟨ε,hε,δ,hδ,ha,hr,ht,C,G,s,hs,hg⟩
    exact ⟨C,G,s,hs⟩
  · rintro ⟨C,G,s,hs⟩
    exact hs.almostRegular

end Speissegger
