module

public import PeriodSchmidNorm.Pairing

@[expose] public section

/-! # An inverse-height bound on the vertical logarithmic derivative of a flat length. -/

noncomputable section

open Set Filter Matrix Complex SharpPeriods.Exponential
open scoped Matrix.Norms.Operator ComplexOrder Topology ContDiff
namespace SharpPeriods.SchmidNorm
open Hodge
variable {r : ℕ}

variable (F : Grading upper r) {z : ℂ} (hz : z∈upper)
def K := Real.sqrt (384 * F.size I)
include hz

theorem energy : z.im ^2 * F.energy z ≤ 96 * F.size I := by
  have hp : 0 < z.im := hz
  have hi : I∈upper := by simp [upper]
  have b : Metric.closedBall z (z.im/2) ⊆ upper := by
    intro w hw
    rw [Metric.mem_closedBall,dist_eq_norm] at hw
    have e := neg_le_of_abs_le ((abs_im_le_norm (w-z)).trans hw)
    rw [sub_im] at e
    change 0 < w.im
    linarith
  have h := schwarz (half_pos hp) (F.size_nonneg hi) (fun _ e => F.energy_smooth (b e))
    (fun w e => by
      have t := b (Metric.ball_subset_closedBall e)
      rw [←F.size_eq t connected_upper hi]
      exact F.curvature t)
  linarith only [h]

theorem vertical (v : Vec r) :
    (P (F.H z) v (B F z *ᵥ v))^2 ≤ 4 * F.energy z * P (F.H z) v v ^2 := by
  let H := F.H z
  let D := Grading.outer v * H
  have hp := F.pos z hz
  have hd : Adjoint H D D := by
    simp only [Adjoint,D,H,conjTranspose_mul,Grading.outer,conjTranspose_vecMulVec,
      star_star,hp.isHermitian.eq,mul_assoc]
  have b : (B F z * B F z).trace.re ≤ 4 * F.energy z := by
    have e := congrArg (fun M : Mat r => M.trace.re) (squares (z:=z) F)
    simp only [trace_add,add_re,trace_mul_comm (F.S z) (F.T z)] at e
    unfold Grading.energy
    linarith only [e,(adjA F hz).nonneg hp]
  have d : D*D = D.trace • D := by
    unfold D Grading.outer
    rw [vecMulVec_mul,vecMulVec_mul_vecMulVec,vecMulVec_smul,trace_vecMulVec,dotProduct_comm]
  have a : (D*D).trace.re ≤ D.trace.re^2 := by
    rw [d,trace_smul,smul_eq_mul,mul_re]
    linarith only [mul_self_nonneg D.trace.im]
  rw [←right,←trace_eq,←mul_assoc,←trace_eq]
  exact (hd.schwarz (adjB F hz) hp).trans ((mul_comm _ _).le.trans
    (mul_le_mul b a (hd.nonneg hp) (mul_nonneg (by norm_num) (F.energy_nonneg hz))))

theorem slope (v : Vec r) :
    z.im * P (F.H z) v (B F z *ᵥ v) ≤ K F * P (F.H z) v v := by
  have hi : I∈upper := by simp [upper]
  have t := Real.sq_sqrt (mul_nonneg (by norm_num : (0:ℝ)≤384) (F.size_nonneg hi))
  have e := mul_le_mul_of_nonneg_right (energy F hz) (sq_nonneg (P (F.H z) v v))
  have f := mul_le_mul_of_nonneg_left (vertical F hz v) (sq_nonneg z.im)
  have a : (z.im * P (F.H z) v (B F z *ᵥ v))^2 ≤ (K F * P (F.H z) v v)^2 := by
    rw [mul_pow,mul_pow,K,t]
    linarith only [e,f]
  exact le_of_sq_le_sq a (mul_nonneg (Real.sqrt_nonneg _) (nonneg _ _ (F.pos z hz)))
end SharpPeriods.SchmidNorm
