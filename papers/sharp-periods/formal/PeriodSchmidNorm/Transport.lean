module

public import PeriodSchmidNorm.Calculus
public import PeriodSchmidNorm.Pairing

@[expose] public section

/-! # An exponential change of frame compatible with translation. -/

noncomputable section

open Set Filter Matrix Complex SharpPeriods.Exponential
open scoped Matrix.Norms.Operator ComplexOrder Topology ContDiff
namespace SharpPeriods.SchmidNorm
open Hodge
variable {r : ℕ}

variable (N : Mat r) (z : ℂ)
def U := NormedSpace.exp (z.re • (-N))
def V := (U N z)ᴴ

theorem smoothU : Smooth (U N) z := by
  have h : Smooth (fun z : ℂ => z.re • (-N)) z :=
    reCLM.contDiff.contDiffAt.smul contDiffAt_const
  exact (NormedSpace.exp_analytic (𝕂:=ℝ) _).contDiffAt.comp z h

theorem smoothV : Smooth (V N) z := (smoothU N z).star

theorem derivative (b : ℂ) : D b (U N) z = b.re • (U N z * (-N)) := by
  have h := (hasDerivAt_exp_smul_const (-N) z.re).hasFDerivAt.comp z reCLM.hasFDerivAt
  exact congrArg (fun L : ℂ →L[ℝ] Mat r => L b) h.fderiv

theorem dxU : D 1 (U N) z = -(U N z * N) := by rw [derivative,one_re,one_smul,mul_neg]
theorem dyU : D I (U N) z = 0 := by rw [derivative,I_re,zero_smul]

theorem dxV : D 1 (V N) z = -(Nᴴ * V N z) := by
  unfold V
  rw [d_star _ (smoothU N z),dxU,conjTranspose_neg,conjTranspose_mul]
theorem dyV : D I (V N) z = 0 := by
  unfold V
  rw [d_star _ (smoothU N z),dyU,conjTranspose_zero]

theorem lapU : lap (U N) z = U N z * N * N := by
  rw [lap,funext (dxU N),funext (dyU N),d_const,add_zero,d_neg,
    d_mul 1 (smoothU N z).diff (differentiableAt_const N),d_const,dxU,mul_zero,zero_add,neg_mul,neg_neg]

theorem lapV : lap (V N) z = Nᴴ * (Nᴴ * V N z) := by
  rw [lap,funext (dxV N),funext (dyV N),d_const,add_zero,d_neg,
    d_mul 1 (differentiableAt_const _) (smoothV N z).diff,d_const,dxV,zero_mul,add_zero,mul_neg,neg_neg]

theorem inverse : NormedSpace.exp (z.re • N) * U N z = 1 := by
  unfold U
  rw [smul_neg,←Matrix.exp_add_of_commute _ _ (Commute.refl (z.re • N)).neg_right,add_neg_cancel,NormedSpace.exp_zero]

theorem faithful {v : Vec r} (h : v≠0) : U N z *ᵥ v ≠ 0 := by
  intro e
  have t := congrArg (fun w => NormedSpace.exp (z.re • N) *ᵥ w) e
  rw [mulVec_mulVec,inverse,one_mulVec,mulVec_zero] at t
  exact h t

theorem axis (y : ℝ) : U N (y*I)=1 := by simp [U]
theorem translation : NormedSpace.exp N * U N (z+1) = U N z := by
  unfold U
  rw [←Matrix.exp_add_of_commute _ _ ((Commute.refl N).neg_right.smul_right _),add_re,one_re,add_smul,one_smul]
  congr 1
  abel
end SharpPeriods.SchmidNorm
