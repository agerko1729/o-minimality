module

public import Speissegger.Resonant.Saddle

/-! # Checks on the resonant branch and the actual expansion -/

noncomputable section
open Set Filter Topology Speissegger.Resonant Speissegger.Question
open FirstOrder.Language.Structure
set_option autoImplicit false

example : ∃ f : ℝ → ℝ, Correspondence f ∧ AlmostRegular f ∧
    (¬∃ g : ℝ → ℝ, AnalyticAt ℝ g 0 ∧ g =ᶠ[𝓝[>] 0] f) ∧
    (∀ r, f r = r/(1-r*Real.log r)) ∧
    ∃ C s, Expansion f C (fun z => Complex.exp (-z)/(1+z*Complex.exp (-z))) s ∧
      ∀ j : ℕ, s.exponent j = (j:ℝ)+1 ∧ s.polynomial j = (-Polynomial.X)^j ∧
        (s.polynomial j).natDegree = j := by
  obtain ⟨_,_,_,_,hc,hx,hn,ha⟩ := Speissegger.resonant
  exact ⟨transit,hc,ha,hn,fun _ => rfl,hx⟩

-- Both analytic conditions can use exactly the specified continuation.
example : ∃ C : ℝ, Expansion transit C continuation series ∧ LogImage C continuation := by
  obtain ⟨C,hC⟩ := expansion_exists
  obtain ⟨D,_,_,he,hi⟩ := hC.shrink
  exact ⟨D,he,hi⟩

example (r : ℝ) (hr : 0 < r) (hr' : r < 1) :
    nextOriented field (gates sides false) (interiors {square})
      (liftPoint (r,1)) (liftPoint (1,r/(1-r*Real.log r))) :=
  (Speissegger.resonant.2.2.2.1 r ⟨hr,hr'⟩).2.2

-- The formula extends analytically through the far endpoint.
-- The language therefore names the entire open-interval graph.
example (d : germs → ℝ) : ∃ r : (expansion d).Relations 2, ∀ z : Fin 2 → ℝ,
    RelMap r z ↔ (0 < z 0 ∧ z 0 < 1) ∧ z 0 / (1-z 0*Real.log (z 0)) = z 1 := by
  let f : germs := ⟨transit,.inl Speissegger.resonant.2.2.2.2.1⟩
  have ha : AnalyticOnNhd ℝ transit (Ioc 0 1) := by
    intro t ht
    have hn : 1-t*Real.log t ≠ 0 := by
      have he := mul_nonpos_of_nonneg_of_nonpos ht.1.le (Real.log_nonpos ht.1.le ht.2)
      linarith
    exact analyticAt_id.div (analyticAt_const.sub (analyticAt_id.mul (analyticAt_log ht.1))) hn
  have h : allowed d f 1 := ⟨zero_lt_one,.inr ha⟩
  let e := (ContinuousLinearMap.proj 0 : (Fin 2 → ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.proj 1)
  exact ⟨Predicate.named _ (.inr ⟨f,1,e,h,rfl⟩),fun _ => Iff.rfl⟩

#check Speissegger.resonant
#print axioms Speissegger.resonant
