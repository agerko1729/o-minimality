module

public import PeriodHodge.Length
public import PeriodHodge.Size
public import PeriodHodge.Translation

@[expose] public section

/-! # The harmonic equation for the Hodge metric in a flat frame. -/

noncomputable section

open Set Filter Matrix Complex SharpPeriods.Exponential
open scoped Matrix.Norms.Operator ComplexOrder Topology ContDiff
namespace SharpPeriods.SchmidNorm
open Hodge
variable {r : ℕ}

variable {U : Set ℂ} (F : Grading U r) {z : ℂ} (hz : z∈U)

def A (z : ℂ) := -(F.T z + F.S z)
def B (z : ℂ) := I • (F.S z - F.T z)

theorem squares : A F z * A F z + B F z * B F z =
    (F.T z * F.S z + F.S z * F.T z) + (F.T z * F.S z + F.S z * F.T z) := by
  unfold A B
  rw [neg_mul_neg,smul_mul_assoc,mul_smul_comm,smul_smul,I_mul_I,neg_one_smul]
  simp only [mul_add,add_mul,mul_sub,sub_mul]
  abel

include hz

theorem adjA : Adjoint (F.H z) (A F z) (A F z) := by
  have h : Adjoint (F.H z) (F.T z + F.S z) (F.S z + F.T z) :=
    (F.adj z hz).add ((F.adj z hz).flip (F.pos z hz).isHermitian)
  rw [add_comm (F.S z)] at h
  unfold A Adjoint
  rw [conjTranspose_neg,neg_mul,mul_neg,h]

theorem adjB : Adjoint (F.H z) (B F z) (B F z) := by
  have h : Adjoint (F.H z) (F.S z - F.T z) (F.T z - F.S z) :=
    ((F.adj z hz).flip (F.pos z hz).isHermitian).sub (F.adj z hz)
  unfold B Adjoint
  rw [conjTranspose_smul,Complex.star_def,conj_I,smul_mul_assoc,mul_smul_comm,h,
    neg_smul,←smul_neg,←mul_neg,neg_sub]

theorem dx : D 1 F.H z = F.H z * A F z := by rw [A,mul_neg,F.d_H hz]

theorem dy : D I F.H z = F.H z * B F z := by
  have e : D 1 F.H z + I • D I F.H z = -(F.H z * F.S z + F.H z * F.S z) := F.db_H hz
  rw [F.d_H hz,mul_add] at e
  apply smul_right_injective (Mat r) I_ne_zero
  change I • D I F.H z = I • (F.H z * B F z)
  rw [B,mul_smul_comm,smul_smul,I_mul_I,neg_one_smul,mul_sub,neg_sub]
  rw [eq_sub_of_add_eq' e]
  abel

theorem harmonic : lap F.H z = F.H z * (A F z * A F z + B F z * B F z) := by
  rw [squares,←db_dz (F.smoothH z hz)]
  have e : dz F.H =ᶠ[𝓝 z] fun w => -(2:ℂ) • (F.H w * F.T w) := by
    filter_upwards [F.isOpen.mem_nhds hz] with w hw
    rw [F.metric w hw,neg_smul,two_smul]
  rw [db,w_congr I e,w_smul _ _ (Smooth.diff ((F.smoothH z hz).mul (F.smoothT hz))),
      w_mul _ (F.smoothH z hz).diff (F.smoothT hz).diff]
  change -(2:ℂ) • (F.H z * db F.T z + db F.H z * F.T z) = _
  rw [F.db_H hz,F.db_T hz,neg_smul,two_smul]
  simp only [Grading.C,bracket,mul_neg,neg_mul,mul_sub,mul_add,add_mul,mul_assoc]
  abel
end SharpPeriods.SchmidNorm
