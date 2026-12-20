module

public import PeriodAdmissibleOperator.Rational

@[expose] public section

/-!
# Properties of the logarithm on a filtered vector space
-/

noncomputable section

namespace SharpPeriods.AdmissibleOperator

open Set Function

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

variable [CharZero K] {A : Module.End K V} {n e : ℕ}

omit [CharZero K] in
theorem log_value (h : A^n=0) : log n A = value A (fun j => (-1:K)^j/(j+1)) n := by
  rw [log, value, Finset.sum_range_succ,pow_eq_zero_of_le (Nat.le_succ n) h,smul_zero,add_zero]

theorem recover (h : A^n=0) : value (log n A) (fun j => ((j+1).factorial:K)⁻¹) n = A := by
  let _ : Algebra ℚ (Module.End K V) := rat
  rw [log_eq,← exp_value (AdmissibleLog.log_nil h),AdmissibleLog.exp_log h,add_sub_cancel_left]

theorem nil (h : (A^e-1)^n=0) : (monodromy n e A)^n=0 := by
  let _ : Algebra ℚ (Module.End K V) := rat
  rw [normalized]
  exact AdmissibleLog.normalized_nil h

theorem independent {m b : ℕ} (he : e≠0) (hb : b≠0) (h : (A^e-1)^n=0) (g : (A^b-1)^m=0) :
    monodromy n e A = monodromy m b A := by
  let _ : Algebra ℚ (Module.End K V) := rat
  rw [normalized,normalized,AdmissibleLog.independent he hb h g]

theorem cover (h : (A^e-1)^n=0) (a : ℕ) :
    monodromy n e (A^a) = (a : K) • monodromy n e A := by
  let _ : Algebra ℚ (Module.End K V) := rat
  rw [normalized,normalized,AdmissibleLog.cover h,← coeff,Rat.cast_natCast]

theorem inverse (h : (A^e-1)^n=0) {B : Module.End K V} (hi : B*A=1) :
    (B^e-1)^n=0 ∧ monodromy n e B = -monodromy n e A := by
  let _ : Algebra ℚ (Module.End K V) := rat
  rw [normalized,normalized]
  exact AdmissibleLog.inverse h hi

end SharpPeriods.AdmissibleOperator
