module

public import PeriodSchmidMatrix.Centered

@[expose] public section

/-! # Uniform bounds on the diagonal of the rescaled Hodge metric. -/

noncomputable section

open Set Filter Matrix Complex SharpPeriods.Exponential
open scoped Matrix.Norms.Operator ComplexOrder Topology ContDiff
namespace SharpPeriods.SchmidMatrix
open Hodge SchmidScale SchmidSplit
variable {r n : ℕ}

open SchmidNorm (P)
abbrev e (i : Fin r) : Vec r := Pi.single i 1

theorem e_read (M : Mat r) (i j : Fin r) : P M (e i) (e j) = (M i j).re := by
  simp [P,e,Pi.star_single]

theorem ei_read (M : Mat r) (i j : Fin r) : P M (I • e i) (e j) = (M i j).im := by
  simp [P,star_smul,smul_dotProduct,e,Pi.star_single]

theorem eii_read (M : Mat r) (i : Fin r) : P M (I • e i) (I • e i) = (M i i).re := by
  simp [P,star_smul,mulVec_smul,smul_dotProduct,dotProduct_smul,e,Pi.star_single]

theorem entry (M : Mat r) (h : M.PosSemidef) (i j : Fin r) :
    ‖M i j‖ ≤ (M i i).re + (M j j).re := by
  have nn (x : Vec r) : 0 ≤ P M x x :=
    (RCLike.nonneg_iff.mp (h.dotProduct_mulVec_nonneg x)).1
  have aux (x y : Vec r) : 2 * |P M x y| ≤ P M x x + P M y y := by
    have a := nn (x+y)
    have b := nn (x-y)
    have c := SchmidNorm.symmetric M x y h.isHermitian
    simp only [SchmidNorm.add₁,SchmidNorm.add₂,SchmidNorm.sub₁,SchmidNorm.sub₂] at a b
    rcases le_total 0 (P M x y) with p|p
    · rw [abs_of_nonneg p]
      linarith
    · rw [abs_of_nonpos p]
      linarith
  have a := aux (e i) (e j)
  have b := aux (I • e i) (e j)
  simp only [e_read,ei_read,eii_read] at a b
  exact (norm_le_abs_re_add_abs_im _).trans (by linarith)

variable (d : Fin r → ℤ) (Q : Mat r) (t : ℝ)
def changeForm := dilation d t⁻¹ * Q * dilation d t⁻¹
def changeOp := dilation d t * Q * dilation d t⁻¹

theorem change_apply (ht : t≠0) (i j : Fin r) :
    changeForm d Q t i j = (t^(-(d i+d j)):ℝ) • Q i j := by
  simp only [changeForm,dilation,mul_diagonal,diagonal_mul,real_smul,
    neg_add, zpow_add₀ ht, _root_.zpow_neg, _root_.inv_zpow, ofReal_mul]
  ring

theorem basis_bound (F : Grading upper r) (N : Mat r) (per : SchmidNorm.Periodic F N)
    (i : Fin r) (hv : e i∈RelativeMonodromy.centered N.mulVecLin (d i)) :
    ∃C : ℝ, ∀t : ℝ, 1≤t → (changeForm d (F.H ((t:ℂ)^2*I)) t i i).re ≤ C := by
  obtain ⟨C,h⟩ := growth F N per _ _ hv
  refine ⟨C,fun y hy => ?_⟩
  have h' := h (y*y) (by nlinarith)
  rw [SchmidNorm.length,e_read,ofReal_mul,←pow_two,mul_zpow] at h'
  have hy' : 0<y := lt_of_lt_of_le zero_lt_one hy
  rw [change_apply _ _ _ hy'.ne',smul_re,smul_eq_mul,_root_.zpow_neg,zpow_add₀ hy'.ne']
  exact (inv_mul_le_iff₀ (by positivity)).mpr (by simpa only [mul_comm C] using h')

end SharpPeriods.SchmidMatrix
