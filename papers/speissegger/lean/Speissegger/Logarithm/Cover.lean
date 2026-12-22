module

public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Tactic.Linarith

/-! # Covering the centre under a bounded holomorphic perturbation -/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace Speissegger.Question

set_option autoImplicit false

/-- A positive dilation plus a bounded perturbation covers the dilated
centre. Apply the maximum modulus principle to the reciprocal of the
difference with the desired value. -/
lemma covers_centre {a K : ℝ} (ha : 0 < a) (hK : 0 < K) {L : ℂ → ℂ} {c : ℂ}
    (hd : DifferentiableOn ℂ L (closedBall c (3*K/a)))
    (hb : ∀ z ∈ closedBall c (3*K/a), ‖L z - (a:ℂ)*z‖ ≤ K) :
    ∃ z ∈ closedBall c (3*K/a), L z = (a:ℂ)*c := by
  let r := 3*K/a
  have hr : 0 < r := by positivity
  have hc : c ∈ closedBall c r := mem_closedBall_self hr.le
  by_contra! hf
  let g := fun z => (L z - (a:ℂ)*c)⁻¹
  have hdg : DifferentiableOn ℂ g (closedBall c r) :=
    (hd.sub_const _).inv (fun z hz => sub_ne_zero.mpr (hf z hz))
  have hfront (z : ℂ) (hz : z ∈ frontier (ball c r)) : ‖g z‖ ≤ (2*K)⁻¹ := by
    have hs := frontier_ball_subset_sphere hz
    have hx := hb z (sphere_subset_closedBall hs)
    have he : ‖(a:ℂ)*z - a*c‖ = 3*K := by
      rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha,
          mem_sphere_iff_norm.mp hs]
      exact mul_div_cancel₀ _ ha.ne'
    have hl : 2*K ≤ ‖L z - (a:ℂ)*c‖ := by
      have ht := dist_triangle ((a:ℂ)*z) (L z) ((a:ℂ)*c)
      rw [dist_comm ((a:ℂ)*z) (L z)] at ht
      simp only [dist_eq_norm,he] at ht
      linarith
    rw [show ‖g z‖ = ‖L z - (a:ℂ)*c‖⁻¹ from norm_inv _]
    exact (inv_le_inv₀ (lt_of_lt_of_le (by positivity) hl) (by positivity)).mpr hl
  have hh := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (hdg.diffContOnCl_ball subset_rfl) hfront (subset_closure (mem_ball_self hr))
  rw [show ‖g c‖ = ‖L c - (a:ℂ)*c‖⁻¹ from norm_inv _] at hh
  have hp : 0 < ‖L c - (a:ℂ)*c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hf c hc))
  have := (inv_le_inv₀ hp (by positivity : 0 < 2*K)).mp hh
  linarith [hb c hc]

end Speissegger.Question
