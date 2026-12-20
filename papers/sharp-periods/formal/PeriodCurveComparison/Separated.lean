module

public import PeriodCurveComparison.Concentration

@[expose] public section

/-!
# Limits of all edge integrals of the concentrating kernel
-/

noncomputable section

open Set Filter Function
open scoped Classical Topology Matrix

namespace SharpPeriods.CurveComparison

namespace Spike
open MeasureTheory intervalIntegral
variable {g z : ℝ → ℂ}

theorem away (hg : Continuous g) (hz : Continuous z) (he : ∀ t ∈ Icc (0:ℝ) 1, z t ≠ 0) :
    Tendsto (fun d => ∫ t in (0:ℝ)..1, weight d (z t)*g t) (𝓝[>] 0) (𝓝 0) := by
  have hb : ∀ᶠ d in 𝓝 (0:ℝ), ∀ t ∈ Icc (0:ℝ) 1, ‖weight d (z t)*g t‖ < 1 := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    have hc : ContinuousAt (fun u : ℝ × ℝ => weight u.1 (z u.2)*g u.2) (0,t) := by
      unfold weight
      apply ContinuousAt.mul _ (by fun_prop)
      apply ContinuousAt.div (by fun_prop) (by fun_prop)
      simp [he t ht]
    exact hc.norm.eventually_lt continuousAt_const (by simp [weight])
  have h : Tendsto (fun d => ∫ t in (0:ℝ)..1, weight d (z t)*g t)
      (𝓝[>] 0) (𝓝 (∫ _ in (0:ℝ)..1, (0:ℂ))) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    · refine Eventually.of_forall fun d => ?_
      have hm : Measurable (fun t => weight d (z t)*g t) := by
        exact (measurable_const.div (measurable_const.add (hz.measurable.pow_const 2))).mul hg.measurable
      exact hm.aestronglyMeasurable
    · filter_upwards [hb.filter_mono nhdsWithin_le_nhds] with d hd
      refine Eventually.of_forall fun t ht => (hd t ?_).le
      exact Ioc_subset_Icc_self (by simpa using ht)
    · exact intervalIntegrable_const
    · refine Eventually.of_forall fun t ht => ?_
      have hx := he t (Ioc_subset_Icc_self (by simpa using ht))
      simpa using (vanish hx).mul_const (g t)
  simpa using h
end Spike

namespace Ladder
open AlgebraicBundleLine (Cut)
variable {s : Finset ℂ} (C : Cut s)
variable (j : Index s)

theorem limit (e : Edge s) {g : ℝ → ℂ} (hg : Differentiable ℝ g) :
    Tendsto (fun d => ∫ t in (0:ℝ)..1, spike C j d (path C e t)*g t) (𝓝[>] 0)
      (𝓝 (if e = chosen j then (Real.pi:ℂ)*g (1/2) else 0)) := by
  by_cases h : e = chosen j
  · subst e
    simpa only [spike,on_axis,Spike.real_weight,ite_true] using Spike.concentration hg
  simp only [h,ite_false]
  exact Spike.away hg.continuous (by unfold parameter path; fun_prop)
    (fun t ht => off_axis C j h ht.1)

end Ladder

end SharpPeriods.CurveComparison
