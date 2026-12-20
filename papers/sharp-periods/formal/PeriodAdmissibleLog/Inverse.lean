module

public import PeriodAdmissibleLog.Formal

@[expose] public section

/-!
# The inverse identities for the finite logarithm and exponential
-/

noncomputable section

namespace SharpPeriods.AdmissibleLog

open scoped BigOperators

variable {A : Type*} [Ring A] [Algebra ℚ A]

variable {n : ℕ} {x : A}

/-- The finite exponential of the finite logarithm is the original operator. -/
theorem exp_log (h : x^n=0) : IsNilpotent.exp (log n x) = 1+x := by
  have z : (evaluate h (PowerSeries.log ℚ))^n = 0 := by
    rw [evaluate_log, log_nil h]
  have e := substitute_exp (evaluate h) PowerSeries.HasSubst.log z
  rw [PowerSeries.subst_exp_log, map_add, map_one, evaluate_X, evaluate_log] at e
  exact e.symm

theorem exp_log_sum (h : x^n=0) :
    ∑ j ∈ Finset.range n, (j.factorial : ℚ)⁻¹ • (log n x)^j = 1+x := by
  rw [← IsNilpotent.exp_eq_sum (log_nil h), exp_log h]

theorem log_exp (h : x^n=0) : log n (IsNilpotent.exp x - 1) = x := by
  have z : (evaluate h (PowerSeries.exp ℚ - 1))^n = 0 := by
    rw [map_sub, map_one, evaluate_exp, exp_nil h]
  have e := substitute_log (evaluate h) PowerSeries.HasSubst.exp_sub_one z
  rw [PowerSeries.subst_log_exp_sub_one, map_sub, map_one, evaluate_X, evaluate_exp] at e
  exact e.symm

theorem injective {x y : A} (hx : IsNilpotent x) (hy : IsNilpotent y)
    (e : IsNilpotent.exp x = IsNilpotent.exp y) : x = y := by
  obtain ⟨m,hm⟩ := hx
  obtain ⟨n,hn⟩ := hy
  rw [← log_exp (pow_eq_zero_of_le (le_max_left m n) hm), e,
    log_exp (pow_eq_zero_of_le (le_max_right m n) hn)]

/-- This is the unique nilpotent logarithm. -/
theorem unique (h : x^n=0) {y : A} (hy : IsNilpotent y) :
    IsNilpotent.exp y = 1+x ↔ y = log n x :=
  ⟨fun e => injective hy ⟨n,log_nil h⟩ (e.trans (exp_log h).symm),fun e => e ▸ exp_log h⟩

end SharpPeriods.AdmissibleLog
