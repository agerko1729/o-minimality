module

public import Speissegger.Resonant.Question
public import Speissegger.Answer.Asymptotics

/-! # A quadratic domain on which the denominator is separated from zero -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Resonant
open Question
set_option autoImplicit false


def divisor (z : ℂ) := 1+z*Complex.exp (-z)

lemma far {C : ℝ} (hc : 1 ≤ C) {z : ℂ} (hz : z ∈ quadratic C) : C ≤ z.re := by
  rw [quadratic_eq] at hz
  obtain ⟨w,a,hw,ha,he,rfl⟩ := hz
  have hh := congrArg Complex.re he
  simp only [pow_two,Complex.mul_re,Complex.add_re,Complex.one_re] at hh
  have hm : 1 ≤ a.re := by nlinarith [sq_nonneg a.im]
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  nlinarith

lemma norm_bound {C : ℝ} (hc : 1 ≤ C) {z : ℂ} (hz : z ∈ quadratic C) : ‖z‖ ≤ 4*z.re^2 := by
  have hp := zero_lt_one.trans_le hc
  have hm := hc.trans (far hc hz)
  have hk : 2/C^2 ≤ (2:ℝ) := (div_le_iff₀ (sq_pos_of_pos hp)).mpr (by nlinarith)
  have hu : |z.im| ≤ 3*z.re^2 := (quadratic_im hp hz hm).trans
    (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  have hh := Complex.norm_le_abs_re_add_abs_im z
  rw [abs_of_pos (zero_lt_one.trans_le hm)] at hh
  nlinarith

lemma small (n : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ R : ℝ, ∀ C ≥ 1, ∀ z ∈ quadratic C,
    R ≤ z.re → ‖z‖^n * Real.exp (-z.re) ≤ ε := by
  have h : Tendsto (fun x : ℝ => (4*x^2)^n * Real.exp (-x)) atTop (𝓝 0) := by
    simpa only [mul_pow,pow_mul,mul_assoc,mul_zero] using
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (2*n)).const_mul ((4:ℝ)^n)
  obtain ⟨R,hR⟩ := eventually_atTop.mp (h.eventually_le_const hε)
  refine ⟨R,fun C hc z hz hr => le_trans ?_ (hR z.re hr)⟩
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (norm_bound hc hz) n)
    (Real.exp_nonneg _)

def Safe (C : ℝ) : Prop := 1 ≤ C ∧ ∀ z ∈ quadratic C, 1/2 ≤ ‖divisor z‖

theorem safe_domain : ∃ C, Safe C := by
  obtain ⟨R,hR⟩ := small 1 (show (0:ℝ)<1/2 by norm_num)
  let C := max 1 R
  have hC : 1 ≤ C := le_max_left _ _
  refine ⟨C,hC,fun z hz => ?_⟩
  have hk : ‖z*Complex.exp (-z)‖ ≤ 1/2 := by
    rw [norm_mul,Complex.norm_exp,Complex.neg_re]
    simpa only [pow_one] using hR C hC z hz ((le_max_right _ _).trans (far hC hz))
  have he : divisor z - z*Complex.exp (-z) = 1 := add_sub_cancel_right _ _
  have hh := norm_sub_le (divisor z) (z*Complex.exp (-z))
  rw [he,norm_one] at hh
  linarith

variable {C : ℝ} {z : ℂ}

theorem Safe.nonzero (h : Safe C) (hz : z ∈ quadratic C) : divisor z ≠ 0 :=
  norm_pos_iff.mp ((show (0:ℝ)<1/2 by norm_num).trans_le (h.2 z hz))

theorem Safe.holomorphic (h : Safe C) : DifferentiableOn ℂ continuation (quadratic C) := by
  intro z hz
  have he : AnalyticAt ℂ (fun z : ℂ => Complex.exp (-z)) z := analyticAt_id.neg.cexp
  exact (he.div (analyticAt_const.add (analyticAt_id.mul he)) (h.nonzero hz)).differentiableAt.differentiableWithinAt

theorem agrees (t : ℝ) : continuation t = (transit (Real.exp (-t)) : ℂ) := by
  unfold continuation transit
  rw [Real.log_exp]
  push_cast
  ring

end Speissegger.Resonant
