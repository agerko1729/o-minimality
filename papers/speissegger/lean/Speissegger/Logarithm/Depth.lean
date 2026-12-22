module

public import Speissegger.Answer.Quadratic

/-! # Dilation and disks in the quadratic domains -/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace Speissegger.Question

set_option autoImplicit false

lemma quadratic_depth {C : ℝ} (hC : 1 ≤ C) {z : ℂ} (hz : z ∈ quadratic C) :
    C ≤ z.re ∧ C * ‖z‖ ≤ 4*z.re^2 := by
  rw [quadratic_eq] at hz
  obtain ⟨w,a,hw,ha,he,hz⟩ := hz
  have hv := congrArg Complex.re he
  simp only [pow_two,Complex.mul_re,Complex.add_re,Complex.one_re] at hv
  have ha₁ : 1 ≤ a.re := by nlinarith only [hv,ha,hw,sq_nonneg a.im]
  have hai : |a.im| ≤ a.re :=
    (sq_le_sq₀ (abs_nonneg _) ha.le).mp (by rw [sq_abs]; nlinarith only [hv,hw])
  have hre : C*a.re ≤ z.re := by
    rw [hz]
    simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    linarith
  have hl : C ≤ z.re := (le_mul_of_one_le_right (by linarith) ha₁).trans hre
  have hr : a.re ≤ z.re := (le_mul_of_one_le_left ha.le hC).trans hre
  have hzr : 0 < z.re := ha.trans_le hr
  have him : z.im = (2*a.re+C)*a.im := by
    have hh := congrArg Complex.im he
    rw [hz]
    simp only [pow_two,Complex.mul_im,Complex.add_im,Complex.one_im,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,zero_add] at hh ⊢
    linarith
  have hn : ‖z‖ ≤ z.re + (2*a.re+C)*a.re := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [abs_of_pos (ha.trans_le hr),him,abs_mul,abs_of_pos (by positivity)]
    gcongr
  refine ⟨hl,?_⟩
  calc
    C * ‖z‖ ≤ C * (z.re + (2*a.re+C)*a.re) := by gcongr
    _ = C*z.re + (2*a.re+C)*(C*a.re) := by ring
    _ ≤ z.re*z.re + (2*z.re+z.re)*z.re := by gcongr
    _ = 4*z.re^2 := by ring

lemma deep_disks (D : ℝ) {a K : ℝ} (ha : 0 < a) (hK : 0 ≤ K) :
    ∀ᶠ C : ℝ in atTop, ∀ z ∈ quadratic C, closedBall ((a:ℂ)*z) K ⊆ Regular.region D 1 := by
  let E := max D 1
  have he : 0 < E := zero_lt_one.trans_le (le_max_right _ _)
  have hd : D ≤ E := le_max_left _ _
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_gt_atTop ((32*E+2*K)/a)] with C hC hlim
  have hm : 32*E+2*K < a*C := by rwa [div_lt_iff₀ ha,mul_comm C a] at hlim
  intro z hz w hw
  obtain ⟨hl,hn⟩ := quadratic_depth hC hz
  have hzl : 0 < z.re := lt_of_lt_of_le (by linarith) hl
  have hz' := (le_abs_self z.re).trans (Complex.abs_re_le_norm z)
  have hr : 32*E+2*K < a*z.re := hm.trans_le (mul_le_mul_of_nonneg_left hl ha.le)
  have hw' : ‖(a:ℂ)*z-w‖ ≤ K := by simpa [dist_eq_norm,norm_sub_rev] using mem_closedBall.mp hw
  have hr' : a*z.re/2 ≤ w.re := by
    have h := ((le_abs_self _).trans (Complex.abs_re_le_norm _)).trans hw'
    simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at h
    linarith
  have hw'' : ‖w‖ ≤ 2*a*‖z‖ := by
    have h := norm_sub_norm_le w ((a:ℂ)*z)
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha,norm_sub_rev] at h
    linarith [mul_le_mul_of_nonneg_left hz' ha.le]
  have h₁ : 32*E * ‖z‖ < 4*a*z.re^2 := by
    have ht : 32*E < a*C := by linarith
    have := mul_lt_mul_of_pos_right ht (hzl.trans_le hz')
    have hf := mul_le_mul_of_nonneg_left hn ha.le
    linarith
  refine ⟨by linarith,?_⟩
  simp only [pow_one]
  change D*‖w‖ < w.re^2
  calc
    _ ≤ E*(2*a*‖z‖) := mul_le_mul hd hw'' (norm_nonneg _) he.le
    _ < (a*z.re/2)^2 := by nlinarith only [mul_lt_mul_of_pos_left h₁ ha]
    _ ≤ w.re^2 := by gcongr

lemma quadratic_disks (D : ℝ) (hd : 0 < D) {a K : ℝ} (ha : 0 < a) (hK : 0 ≤ K) :
    ∀ᶠ C : ℝ in atTop, ∀ z ∈ quadratic C, closedBall ((a:ℂ)*z) K ⊆ quadratic D := by
  obtain ⟨B,hB⟩ := Regular.quadratic_inner D hd
  rw [← quadratic_eq] at hB
  filter_upwards [deep_disks B ha hK] with C hC z hz
  exact (hC z hz).trans hB

end Speissegger.Question
