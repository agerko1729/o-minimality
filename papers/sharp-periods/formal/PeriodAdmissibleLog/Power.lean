module

public import PeriodAdmissibleLog.Inverse

@[expose] public section

/-!
# Powers and inverses of unipotent transformations
-/

noncomputable section

namespace SharpPeriods.AdmissibleLog

open scoped BigOperators

variable {A : Type*} [Ring A] [Algebra ℚ A]

variable {n : ℕ} {x : A}

theorem scale_nil (h : x^n=0) (q : ℚ) : (q • x)^n=0 := by
  rw [smul_pow, h, smul_zero]

theorem exp_scale (h : x^n=0) (a : ℕ) :
    IsNilpotent.exp ((a : ℚ) • x) = (IsNilpotent.exp x)^a := by
  induction a with
  | zero => simp
  | succ a ih =>
    have c : Commute ((a : ℚ) • x) x := (Commute.refl x).smul_left _
    rw [Nat.cast_succ, add_smul, one_smul, IsNilpotent.exp_add_of_commute c
      ⟨n,scale_nil h _⟩ ⟨n,h⟩, ih, pow_succ]

theorem power_nil (h : (x-1)^n=0) (a : ℕ) : (x^a-1)^n=0 := by
  have t := exp_nil (scale_nil (log_nil h) (a : ℚ))
  rw [exp_scale (log_nil h), exp_log h, add_sub_cancel] at t
  exact t

theorem log_pow (h : (x-1)^n=0) (a : ℕ) :
    log n (x^a-1) = (a : ℚ) • log n (x-1) := by
  have t := log_exp (scale_nil (log_nil h) (a : ℚ))
  rw [exp_scale (log_nil h), exp_log h, add_sub_cancel] at t
  exact t

theorem inverse_exp (h : (x-1)^n=0) {y : A} (hi : y*x=1) :
    IsNilpotent.exp (-(log n (x-1))) = y := by
  have t := IsNilpotent.exp_mul_exp_neg_self (show IsNilpotent (log n (x-1)) from ⟨n,log_nil h⟩)
  rw [exp_log h, add_sub_cancel] at t
  generalize IsNilpotent.exp (-(log n (x-1))) = z at t ⊢
  rw [← one_mul z, ← hi, mul_assoc, t, mul_one]

theorem inverse_nil (h : (x-1)^n=0) {y : A} (hi : y*x=1) : (y-1)^n=0 := by
  have t := exp_nil (scale_nil (log_nil h) (-1))
  rwa [neg_one_smul, inverse_exp h hi] at t

theorem log_inv (h : (x-1)^n=0) {y : A} (hi : y*x=1) :
    log n (y-1) = -log n (x-1) := by
  have t := log_exp (scale_nil (log_nil h) (-1))
  rwa [neg_one_smul, inverse_exp h hi] at t

end SharpPeriods.AdmissibleLog
