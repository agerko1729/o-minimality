module

public import PeriodAdmissibleLog.Formula
public import PeriodAdmissibleLog.Evaluation

@[expose] public section

/-!
# The finite polynomials as substitutions of formal series
-/

noncomputable section

namespace SharpPeriods.AdmissibleLog

open scoped BigOperators

variable {A : Type*} [Ring A] [Algebra ℚ A]

variable {n : ℕ} {x : A} (f : PowerSeries ℚ →ₐ[ℚ] A)

theorem exp_value (h : (f PowerSeries.X)^n=0) :
    f (PowerSeries.exp ℚ) = IsNilpotent.exp (f PowerSeries.X) := by
  rw [IsNilpotent.exp_eq_sum h, terms f h]
  simp [PowerSeries.coeff_exp]

theorem log_value (h : (f PowerSeries.X)^n=0) :
    f (PowerSeries.log ℚ) = log n (f PowerSeries.X) := by
  rw [terms f (pow_eq_zero_of_le (Nat.le_succ n) h), Finset.sum_range_succ']
  simp [log, PowerSeries.coeff_log, pow_succ]

theorem evaluate_log (h : x^n=0) :
    evaluate h (PowerSeries.log ℚ) = log n x := by
  rw [log_value (evaluate h) (n:=n) (by rw [evaluate_X,h]), evaluate_X]

theorem evaluate_exp (h : x^n=0) :
    evaluate h (PowerSeries.exp ℚ) = IsNilpotent.exp x := by
  rw [exp_value (evaluate h) (n:=n) (by rw [evaluate_X,h]), evaluate_X]

theorem log_nil (h : x^n=0) : (log n x)^n=0 := by
  rw [← evaluate_log h]
  exact nil_value (evaluate h) (by rw [evaluate_X,h]) PowerSeries.constantCoeff_log

theorem exp_nil (h : x^n=0) : (IsNilpotent.exp x - 1)^n=0 := by
  rw [← evaluate_exp h, ← map_one (evaluate h), ← map_sub]
  exact nil_value (evaluate h) (by rw [evaluate_X,h]) (by simp)

variable {g : PowerSeries ℚ} (e : PowerSeries.HasSubst g)

theorem substitute_X :
    (f.comp (PowerSeries.substAlgHom e)) PowerSeries.X = f g := by
  rw [AlgHom.comp_apply, PowerSeries.coe_substAlgHom, PowerSeries.subst_X e]

include e in
theorem substitute_exp (h : (f g)^n=0) :
    f ((PowerSeries.exp ℚ).subst g) = IsNilpotent.exp (f g) := by
  have t := exp_value (f.comp (PowerSeries.substAlgHom e)) (n:=n) (by rw [substitute_X,h])
  rw [substitute_X, AlgHom.comp_apply, PowerSeries.coe_substAlgHom] at t
  exact t

include e in
theorem substitute_log (h : (f g)^n=0) :
    f ((PowerSeries.log ℚ).subst g) = log n (f g) := by
  have t := log_value (f.comp (PowerSeries.substAlgHom e)) (n:=n) (by rw [substitute_X,h])
  rw [substitute_X, AlgHom.comp_apply, PowerSeries.coe_substAlgHom] at t
  exact t

end SharpPeriods.AdmissibleLog
