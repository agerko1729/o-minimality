module

public import PeriodSchmidMatrix.Entries

@[expose] public section

/-! # Domination of signed orthogonal projections by the Hodge metric. -/

noncomputable section

open Set Filter Matrix Complex SharpPeriods.Exponential
open scoped Matrix.Norms.Operator ComplexOrder Topology ContDiff
namespace SharpPeriods.SchmidMatrix
open Hodge SchmidScale SchmidSplit
variable {r n : ℕ}

variable (d : Fin r → ℤ) (Q : Mat r) (P : Pieces r n)

theorem change_positive {H : Mat r} (h : H.PosSemidef) (t : ℝ) :
    (changeForm d H t).PosSemidef := by
  simpa only [dilation_star,changeForm] using h.conjTranspose_mul_mul_same (dilation d t⁻¹)

theorem projection {H E : Mat r} (h : H.PosSemidef) (adj : Adjoint H E E)
    (mul : E*E=E) : (H*E).PosSemidef := by
  have hp := h.conjTranspose_mul_mul_same E
  rwa [adj,mul_assoc,mul] at hp

theorem projection_le {H E : Mat r} (h : H.PosSemidef) (adj : Adjoint H E E)
    (mul : E*E=E) (t : ℝ) (i : Fin r) :
    (changeForm d (H*E) t i i).re ≤ (changeForm d H t i i).re := by
  have a : Adjoint H (1-E) (1-E) := by
    unfold Adjoint
    rw [conjTranspose_sub,conjTranspose_one,sub_mul,mul_sub,one_mul,mul_one,adj]
  have b : (1-E)*(1-E) = 1-E := by simp [sub_mul,mul_sub,mul]
  have hp := (change_positive d (projection h a b) t).diag_nonneg (i := i)
  simp only [mul_sub,mul_one,changeForm,sub_mul,Matrix.sub_apply] at hp
  exact sub_nonneg.mp (RCLike.nonneg_iff.mp hp).1

theorem signed_bound (h : (Q*P.J).PosDef) (k : Fin n)
    (a : Adjoint Q (P.E k) (P.E k)) (t : ℝ) (i j : Fin r) :
    ‖changeForm d (Q*P.E k) t i j‖ ≤
      (changeForm d (Q*P.J) t i i).re + (changeForm d (Q*P.J) t j j).re := by
  have ad : Adjoint (Q*P.J) (P.E k) (P.E k) := by
    unfold Adjoint
    rw [←mul_assoc,a,mul_assoc,mul_assoc,P.right,P.left]
  have m : P.E k * P.E k = P.E k := by rw [P.mul,ite_eq_left rfl]
  have hp := change_positive d (projection h.posSemidef ad m) t
  have le := projection_le d h.posSemidef ad m t
  have b := (entry _ hp i j).trans (add_le_add (le i) (le j))
  rw [mul_assoc Q,P.left,mul_smul_comm] at b
  simpa only [changeForm,mul_smul_comm,smul_mul_assoc,Matrix.smul_apply,norm_smul,
    norm_pow,norm_neg,norm_one,one_pow,one_mul] using b

theorem change_product (X : Mat r) (t : ℝ) (ht : t≠0) :
    changeForm d Q t * changeOp d X t = changeForm d (Q*X) t := by
  simp only [changeForm,changeOp,mul_assoc,←mul_assoc (dilation d t⁻¹) (dilation d t),
    inv_dilation d t ht,one_mul]

theorem square : P.J * P.J = 1 := by
  change P.J * (∑i,(-1:ℝ)^i.val • P.E i) = 1
  simp only [Finset.mul_sum,mul_smul_comm,P.left,smul_smul,←mul_pow,neg_mul_neg,
    one_mul,one_pow,one_smul,P.total]

end SharpPeriods.SchmidMatrix
