module

public import PeriodCurveComparison.Spike
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# Mass and first moment of the concentrating kernels
-/

noncomputable section

open Set Filter Function
open scoped Classical Topology Matrix

namespace SharpPeriods.CurveComparison

namespace Spike
open MeasureTheory intervalIntegral
variable {d : ℝ}

def bell (d t : ℝ) := d / (d^2 + (t-1/2)^2)

theorem real_weight (d t : ℝ) : weight d (↑(t-1/2) : ℂ) = (bell d t : ℂ) := by
  simp [weight,bell]

theorem bell_cont (hd : 0 < d) : Continuous (bell d) := by
  unfold bell
  exact continuous_const.div (by fun_prop) (fun _ => by positivity)

theorem moment (hd : 0 < d) (t : ℝ) : |bell d t * (t-1/2)| ≤ 1 := by
  rw [bell,div_mul_eq_mul_div,abs_div,abs_mul,abs_of_pos hd,abs_of_pos (by positivity : 0 < d^2 + (t-1/2)^2),
    div_le_one (by positivity)]
  nlinarith [sq_nonneg (d - |t-1/2|),sq_abs (t-1/2)]

theorem value (hd : 0 < d) : (∫ t in (0:ℝ)..1, bell d t) = 2 * Real.arctan ((1/2) * d⁻¹) := by
  have h (t : ℝ) : HasDerivAt (fun x => Real.arctan ((x-1/2)/d)) (bell d t) t := by
    apply ((((hasDerivAt_id' t).sub_const (1/2)).div_const d).arctan).congr_deriv
    unfold bell
    field_simp
  rw [integral_eq_sub_of_hasDerivAt (fun t _ => h t) ((bell_cont hd).intervalIntegrable _ _)]
  rw [show (1:ℝ) - 1/2 = 1/2 by norm_num,zero_sub,neg_div,Real.arctan_neg]
  simp only [div_eq_mul_inv]
  ring

theorem mass : Tendsto (fun d => ∫ t in (0:ℝ)..1, bell d t) (𝓝[>] 0) (𝓝 Real.pi) := by
  have h := (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
    (Tendsto.const_mul_atTop (show (0:ℝ) < 1/2 by norm_num) tendsto_inv_nhdsGT_zero)
  rw [← show 2 * (Real.pi/2) = Real.pi by ring]
  exact (h.const_mul 2).congr' (eventually_mem_nhdsWithin.mono fun _ hd => (value hd).symm)

theorem vanish {z : ℂ} (h : z ≠ 0) : Tendsto (fun d => weight d z) (𝓝[>] 0) (𝓝 0) := by
  have hc : ContinuousAt (fun d => weight d z) 0 := by
    unfold weight
    apply ContinuousAt.div (by fun_prop) (by fun_prop)
    simp [h]
  simpa [weight] using hc.mono_left (nhdsWithin_le_nhds (s := Ioi 0))

end Spike

end SharpPeriods.CurveComparison
