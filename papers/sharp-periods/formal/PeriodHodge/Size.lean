module

public import PeriodHodge.Curvature
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# The squared norm of the grading is constant
-/

noncomputable section

open Set Filter Matrix Complex SharpPeriods.Exponential
open scoped Matrix.Norms.Operator ComplexOrder Topology

namespace SharpPeriods.Hodge

namespace Grading

variable {U : Set ℂ} {r : ℕ} (F : Grading U r) {z : ℂ} (hz : z ∈ U)

private theorem real_derivative_zero {f : ℂ → ℂ} (h₁ : dz f z = 0) (h₂ : db f z = 0) :
    fderiv ℝ f z = 0 := by
  change D 1 f z + (-I) * D I f z = 0 at h₁
  change D 1 f z + I * D I f z = 0 at h₂
  have k₁ : D 1 f z = 0 := by linear_combination (h₁ + h₂) / 2
  have k₂ : D I f z = 0 := by
    rw [k₁, zero_add] at h₂
    exact (mul_eq_zero.mp h₂).resolve_left I_ne_zero
  ext w
  have e : w.re • (1 : ℂ) + w.im • I = w := by simp [real_smul, re_add_im]
  change fderiv ℝ f z w = 0
  rw [← e, map_add, map_smul, map_smul]
  change w.re • D 1 f z + w.im • D I f z = 0
  rw [k₁, k₂, smul_zero, smul_zero, add_zero]

include hz

private theorem trace_derivative : fderiv ℝ (fun w => (F.G w * F.G w).trace) z = 0 := by
  have h (B : Mat r) : (F.G z * bracket (F.G z) B).trace = 0 := by
    rw [← trace_bracket, bracket, sub_self, zero_mul, trace_zero]
  have g := F.smoothG z hz
  have k (s : ℂ) (hk : (F.G z * W s F.G z).trace = 0) :
      W s (fun w => (F.G w * F.G w).trace) z = 0 := by
    rw [w_trace _ (g.mul g), w_mul _ g.diff g.diff, trace_add, trace_mul_comm (W s F.G z),
      hk, add_zero]
  apply real_derivative_zero
  · apply k
    have e := h (dz F.G z)
    rw [F.lower z hz, mul_neg, trace_neg, neg_eq_zero] at e
    exact e
  · apply k
    have e := h (-db F.G z)
    rw [F.upper z hz, mul_neg, trace_neg, neg_eq_zero] at e
    exact e

theorem size_eq (hu : IsPreconnected U) {w : ℂ} (hw : w ∈ U) : F.size z = F.size w := by
  let g := fun x => (F.G x * F.G x).trace
  have hd : DifferentiableOn ℝ g U := fun x hx =>
    (Smooth.trace ((F.smoothG x hx).mul (F.smoothG x hx))).diff.differentiableWithinAt
  exact congrArg Complex.re
    (F.isOpen.is_const_of_fderiv_eq_zero hu hd (fun _ h => F.trace_derivative h) hz hw)

end Grading

end SharpPeriods.Hodge
