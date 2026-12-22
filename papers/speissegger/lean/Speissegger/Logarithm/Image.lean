module

public import Speissegger.Logarithm.Leading
public import Speissegger.Logarithm.Depth
public import Speissegger.Logarithm.Cover

/-! # The logarithm-image condition follows on a deeper quadratic domain -/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace Speissegger.Question

set_option autoImplicit false

variable {s : DulacSeries} {G : ℂ → ℂ} {C : ℝ} {f : ℝ → ℝ}

lemma quadratic_nested (D : ℝ) (hd : 0 < D) :
    ∀ᶠ C : ℝ in atTop, quadratic C ⊆ quadratic D := by
  filter_upwards [quadratic_disks D hd (a := 1) (K := 0) zero_lt_one le_rfl] with C hC z hz
  apply hC z hz
  simp

lemma log_image_of_bounded {L : ℂ → ℂ} {a K : ℝ} (hC : 0 < C) (ha : 0 < a) (hK : 0 < K)
    (hl : DifferentiableOn ℂ L (quadratic C)) (hh : ∀ z ∈ quadratic C, Complex.exp (-L z) = G z)
    (hb : ∀ z ∈ quadratic C, ‖L z - (a:ℂ)*z‖ ≤ K) : LogImage C G := by
  refine ⟨L,hl,hh,?_⟩
  obtain ⟨D,hd,hD⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (quadratic_disks C hC (inv_pos.mpr ha) (K := 3*K/a) (by positivity))).exists
  refine ⟨D,hd,?_,fun E he _ => ?_⟩
  · intro w hw
    have hsub := hD w hw
    obtain ⟨z,hz,eq⟩ := covers_centre ha hK (hl.mono hsub) fun z hz => hb z (hsub hz)
    refine ⟨z,hsub hz,?_⟩
    rw [eq,← mul_assoc,← Complex.ofReal_mul,mul_inv_cancel₀ ha.ne',Complex.ofReal_one,one_mul]
  · obtain ⟨F,hf,hi,hf'⟩ := ((eventually_gt_atTop (0:ℝ)).and
      ((quadratic_nested C hC).and (quadratic_disks E he ha hK.le))).exists
    refine ⟨F,hf,fun z hz => ⟨hi hz,hf' z hz ?_⟩⟩
    simpa only [mem_closedBall,dist_eq_norm] using hb z (hi hz)

theorem Expansion.shrink (h : Expansion f C G s) :
    ∃ D > 0, quadratic D ⊆ quadratic C ∧ Expansion f D G s ∧ LogImage D G := by
  obtain ⟨K,hk,R,hR⟩ := h.log_bound
  obtain ⟨D,hd,hr,hi⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((eventually_ge_atTop R).and (quadratic_nested C h.1))).exists
  have hd' := zero_lt_one.trans_le hd
  have hg := h.2.1.mono hi
  have hb (z : ℂ) (hz : z ∈ quadratic D) := hR z (hi hz) (hr.trans (quadratic_depth hd hz).1)
  refine ⟨D,hd',hi,⟨hd',hg,h.2.2.1,?_⟩,?_⟩
  · intro n ε he
    obtain ⟨T,hT⟩ := h.2.2.2 n ε he
    exact ⟨T,fun z hz => hT z (hi hz)⟩
  · apply log_image_of_bounded hd' s.positive hk (logarithm_diff hg fun z hz => (hb z hz).1)
      (fun z hz => exp_logarithm (hb z hz).1)
    intro z hz
    rw [logarithm,sub_sub_cancel_left,norm_neg]
    exact (hb z hz).2

end Speissegger.Question
