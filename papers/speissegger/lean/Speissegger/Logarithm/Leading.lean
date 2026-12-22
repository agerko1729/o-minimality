module

public import Speissegger.Answer.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! # Removal of the leading exponential in a Dulac series -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Question

set_option autoImplicit false

def normalized (s : DulacSeries) (G : ℂ → ℂ) (z : ℂ) :=
  G z * Complex.exp ((s.exponent 0:ℂ)*z)

variable {s : DulacSeries} {G : ℂ → ℂ} {C : ℝ} {f : ℝ → ℝ}

lemma leading_factor (s : DulacSeries) (G : ℂ → ℂ) (z : ℂ) :
    G z = normalized s G z * Complex.exp (-((s.exponent 0:ℂ)*z)) := by
  rw [normalized,mul_assoc,← Complex.exp_add,add_neg_cancel,Complex.exp_zero,mul_one]

lemma Expansion.leading_limit (h : Expansion f C G s) {c : ℝ} (hc : s.polynomial 0 = Polynomial.C c) :
    Tendsto (normalized s G) (towards C) (𝓝 (c:ℂ)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨R,hR⟩ := h.2.2.2 0 (ε/2) (half_pos hε)
  apply towards_test.mpr
  refine ⟨R,fun z hz hr => ?_⟩
  have h' := hR z hz hr
  have hs : s.partialSum 0 z = (c:ℂ)*Complex.exp (-((s.exponent 0:ℂ)*z)) := by
    simp [DulacSeries.partialSum,hc]
  rw [leading_factor s G z,hs,← sub_mul,norm_mul,Complex.norm_exp] at h'
  simp only [Complex.neg_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,neg_mul] at h'
  rw [dist_eq_norm]
  exact ((mul_le_mul_iff_left₀ (Real.exp_pos _)).mp h').trans_lt (half_lt_self hε)

lemma Expansion.log_bound (h : Expansion f C G s) :
    ∃ K > (0:ℝ), ∃ R : ℝ, ∀ z ∈ quadratic C, R ≤ z.re →
       normalized s G z ∈ Complex.slitPlane ∧ ‖Complex.log (normalized s G z)‖ ≤ K := by
  obtain ⟨c,hc,hs⟩ := s.leading
  have hf := h.leading_limit hs
  have hz : (c:ℂ) ∈ Complex.slitPlane := Or.inl hc
  let K := ‖Complex.log (c:ℂ)‖+1
  have ht := ((analyticAt_clog hz).continuousAt.norm).tendsto.comp hf
  refine ⟨K,by positivity,towards_test.mp ?_⟩
  filter_upwards [hf.eventually (Complex.isOpen_slitPlane.eventually_mem hz),
    ht.eventually (gt_mem_nhds (lt_add_one _))] with z h₁ h₂
  exact ⟨h₁,h₂.le⟩

def logarithm (s : DulacSeries) (G : ℂ → ℂ) (z : ℂ) :=
  (s.exponent 0:ℂ)*z - Complex.log (normalized s G z)

lemma exp_logarithm {z : ℂ} (hz : normalized s G z ∈ Complex.slitPlane) :
    Complex.exp (-logarithm s G z) = G z := by
  rw [logarithm,neg_sub,sub_eq_add_neg,Complex.exp_add,Complex.exp_log (Complex.slitPlane_ne_zero hz)]
  exact (leading_factor s G z).symm

lemma logarithm_diff {D : Set ℂ} (hG : DifferentiableOn ℂ G D)
    (hz : ∀ z ∈ D, normalized s G z ∈ Complex.slitPlane) :
    DifferentiableOn ℂ (logarithm s G) D := by
  have ha : DifferentiableOn ℂ (fun z => (s.exponent 0:ℂ)*z) D := by fun_prop
  exact ha.sub ((hG.mul ha.cexp).clog hz)

end Speissegger.Question
