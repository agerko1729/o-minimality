module

public import PeriodCurveComparison.Mass
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-!
# Convergence against differentiable test functions on a vertical path
-/

noncomputable section

open Set Filter Function
open scoped Classical Topology Matrix

namespace SharpPeriods.CurveComparison

namespace Spike
open MeasureTheory intervalIntegral
variable {d : ℝ}

variable {g : ℝ → ℂ}

theorem error_zero (hg : Differentiable ℝ g) :
    Tendsto (fun d => ∫ t in (0:ℝ)..1, (bell d t : ℂ) * (g t - g (1/2)))
      (𝓝[>] 0) (𝓝 0) := by
  let k := dslope g (1/2)
  have hc : Continuous k := continuousOn_univ.mp
    ((continuousOn_dslope univ_mem).mpr ⟨hg.continuous.continuousOn,hg _⟩)
  have h : Tendsto (fun d => ∫ t in (0:ℝ)..1, (bell d t : ℂ) * (g t - g (1/2)))
      (𝓝[>] 0) (𝓝 (∫ _ in (0:ℝ)..1, (0:ℂ))) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun t => ‖k t‖)
    · filter_upwards [self_mem_nhdsWithin] with d hd
      exact ((Complex.continuous_ofReal.comp (bell_cont hd)).mul
        (hg.continuous.sub continuous_const)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with d hd
      refine Eventually.of_forall fun t _ => ?_
      rw [← sub_smul_dslope g (1/2) t,Complex.real_smul,← mul_assoc,← Complex.ofReal_mul,norm_mul,
        Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (moment hd t)
    · exact hc.norm.intervalIntegrable _ _
    · refine Eventually.of_forall fun t _ => ?_
      by_cases h : t = 1/2
      · simp [h]
      have ht := (vanish (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr h))).mul_const (g t - g (1/2))
      simpa only [real_weight,zero_mul] using ht
  simpa using h

theorem concentration (hg : Differentiable ℝ g) :
    Tendsto (fun d => ∫ t in (0:ℝ)..1, (bell d t : ℂ)*g t)
      (𝓝[>] 0) (𝓝 ((Real.pi:ℂ)*g (1/2))) := by
  have h := (error_zero hg).add (mass.ofReal.mul_const (g (1/2)))
  rw [zero_add] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with d hd
  have hc : Continuous (fun t => (bell d t : ℂ)) := Complex.continuous_ofReal.comp (bell_cont hd)
  simp_rw [mul_sub]
  have he : IntervalIntegrable (fun t => (bell d t : ℂ)*g t) volume 0 1 :=
    (hc.mul hg.continuous).intervalIntegrable _ _
  have hf : IntervalIntegrable (fun t => (bell d t : ℂ)*g (1/2)) volume 0 1 :=
    (hc.mul continuous_const).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub he hf,
    intervalIntegral.integral_mul_const,intervalIntegral.integral_ofReal,sub_add_cancel]

end Spike

end SharpPeriods.CurveComparison
