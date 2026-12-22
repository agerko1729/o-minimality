module

public import Speissegger.Example.SaddleNode

/-! # Semantic checks for the spherical saddle-node correspondence -/

noncomputable section
open Set Filter Topology Speissegger.Example Speissegger.Question
open FirstOrder.Language.Structure
set_option autoImplicit false

-- A genuine nonanalytic germ, even restricting equality to the right.
example : ∃ f : ℝ → ℝ, Correspondence f ∧
    (∀ t > 0, f t = Real.exp (1-1/t)) ∧
    ¬∃ g : ℝ → ℝ, AnalyticAt ℝ g 0 ∧ g =ᶠ[𝓝[>] 0] f := by
  exact ⟨transit,Speissegger.saddle_node.2.2.2.2.1,fun _ h => transit_formula h,
    Speissegger.saddle_node.2.2.2.2.2.2⟩

-- The relation describes a nondefault passage on the entire unit interval.
example (t : ℝ) (ht : 0 < t) (ht' : t < 1) :
    nextOriented node (gates sides false) (interiors {square})
      (liftPoint (t,1)) (liftPoint (1,Real.exp (1-1/t))) := by
  rw [← transit_formula ht]
  exact (Speissegger.saddle_node.2.2.2.1 t ⟨ht,ht'⟩).2.2

-- This particular composition is analytic through the far endpoint.
-- The germ language thus names the entire graph on (0,1).
example (d : germs → ℝ) : ∃ r : (expansion d).Relations 2, ∀ z : Fin 2 → ℝ,
    RelMap r z ↔ (0 < z 0 ∧ z 0 < 1) ∧ Real.exp (1-1/z 0) = z 1 := by
  let f : germs := ⟨transit,.inl Speissegger.saddle_node.2.2.2.2.1⟩
  have ha : AnalyticOnNhd ℝ transit (Ioc 0 1) := by
    intro t ht
    have hg : AnalyticAt ℝ (fun t => Real.exp (1-1/t)) t :=
      (analyticAt_const.sub (analyticAt_const.div analyticAt_id ht.1.ne')).rexp
    exact hg.congr ((lt_mem_nhds ht.1).mono fun _ hx => (transit_formula hx).symm)
  have h : allowed d f 1 := ⟨zero_lt_one,.inr ha⟩
  let e := (ContinuousLinearMap.proj 0 : (Fin 2 → ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.proj 1)
  refine ⟨Predicate.named _ (.inr ⟨f,1,e,h,rfl⟩),fun z => ?_⟩
  change (0 < z 0 ∧ z 0 < 1) ∧ transit (z 0) = z 1 ↔ _
  by_cases ht : 0 < z 0
  · rw [transit_formula ht]
  simp only [ht,false_and]

#check Speissegger.saddle_node
#print axioms Speissegger.saddle_node
