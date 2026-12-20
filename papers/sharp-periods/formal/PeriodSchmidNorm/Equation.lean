module

public import PeriodSchmidNorm.Transport

@[expose] public section

/-! # Laplacian of the periodic metric in the transported frame. -/

noncomputable section

open Set Filter Matrix Complex SharpPeriods.Exponential
open scoped Matrix.Norms.Operator ComplexOrder Topology ContDiff
namespace SharpPeriods.SchmidNorm
open Hodge
variable {r : ℕ}

variable (F : Grading upper r) (N : Mat r) {z : ℂ} (hz : z∈upper)

def Metric (F : Grading upper r) (N : Mat r) (z : ℂ) := V N z * F.H z * U N z
def cov (F : Grading upper r) (N : Mat r) (z : ℂ) (M : Mat r) := V N z * (F.H z * M) * U N z

def Periodic := ∀z∈upper,F.H (z+1)=(NormedSpace.exp N)ᴴ * F.H z * NormedSpace.exp N

include hz

theorem period (h : Periodic F N) : Metric F N (z+1) = Metric F N z := by
  unfold Metric V
  rw [h z hz,←mul_assoc,←mul_assoc,←conjTranspose_mul,translation,mul_assoc,translation]

theorem smooth : Smooth (Metric F N) z :=
  ((smoothV N z).mul (F.smoothH z hz)).mul (smoothU N z)

theorem horizontal : D 1 (Metric F N) z = cov F N z (A F z) - Nᴴ * Metric F N z - Metric F N z * N := by
  unfold Metric cov
  rw [d_mul 1 (Smooth.diff ((smoothV N z).mul (F.smoothH z hz))) (smoothU N z).diff,
    d_mul 1 (smoothV N z).diff (F.smoothH z hz).diff,dxU,dxV,dx F hz]
  simp only [mul_neg,neg_mul,add_mul,mul_assoc]
  abel

theorem height : D I (Metric F N) z = cov F N z (B F z) := by
  unfold Metric cov
  rw [d_mul I (Smooth.diff ((smoothV N z).mul (F.smoothH z hz))) (smoothU N z).diff,
    d_mul I (smoothV N z).diff (F.smoothH z hz).diff,dyU,dyV,dy F hz,mul_zero,zero_mul,add_zero,zero_add]

theorem lap_metric : lap (Metric F N) z =
    let C := cov F N z (A F z)
    let M := Metric F N z
    let X := Nᴴ * M * N - Nᴴ * C - C * N
    cov F N z (A F z * A F z + B F z * B F z) + Nᴴ * (Nᴴ * M) + M * N * N + X + X := by
  dsimp only
  unfold Metric cov
  have u := smoothU N z
  have v := smoothV N z
  have h := F.smoothH z hz
  rw [lap_mul (v.mul h) u,lap_mul v h,d_mul 1 v.diff h.diff,dxU,dxV,dx F hz,dyU,dyV,lapU,lapV,harmonic F hz]
  simp only [mul_zero,zero_mul,add_zero,mul_neg,neg_mul,add_mul,mul_assoc]
  abel

end SharpPeriods.SchmidNorm
