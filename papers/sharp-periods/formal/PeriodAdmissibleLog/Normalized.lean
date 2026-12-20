module

public import PeriodAdmissibleLog.Power

@[expose] public section

/-!
# The logarithm of the unipotent part before base change
-/

noncomputable section

namespace SharpPeriods.AdmissibleLog

open scoped BigOperators

variable {A : Type*} [Ring A] [Algebra ℚ A]

variable {x : A} {n m e b : ℕ}

/-- Logarithm per positive turn, computed after unipotent base change. -/
def normalized (n e : ℕ) (x : A) : A :=
  (e : ℚ)⁻¹ • log n (x^e-1)

theorem normalized_nil (h : (x^e-1)^n=0) : (normalized n e x)^n = 0 :=
  scale_nil (log_nil h) _

theorem rescale (he : e ≠ 0) :
    (e : ℚ) • normalized n e x = log n (x^e-1) := by
  rw [normalized, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr he), one_smul]

/-- The result is independent of both the nilpotence bound and the
ramification index. Compare on the common cover. -/
theorem independent (he : e ≠ 0) (hb : b ≠ 0) (h : (x^e-1)^n=0) (g : (x^b-1)^m=0) :
    normalized n e x = normalized m b x := by
  have p := power_nil h b
  have q := power_nil g e
  have t : (x^e)^b = (x^b)^e := by rw [← pow_mul, ← pow_mul, mul_comm]
  rw [t] at p
  have u : (b : ℚ) • log n (x^e-1) = (e : ℚ) • log m (x^b-1) := by
    rw [← log_pow h, ← log_pow g, t]
    exact log_eq p q
  rw [← rescale he, ← rescale hb, smul_comm (b : ℚ)] at u
  exact (smul_right_injective A (Nat.cast_ne_zero.mpr hb : (b : ℚ) ≠ 0))
    ((smul_right_injective A (Nat.cast_ne_zero.mpr he : (e : ℚ) ≠ 0)) u)

theorem cover (h : (x^e-1)^n=0) (a : ℕ) :
    normalized n e (x^a) = (a : ℚ) • normalized n e x := by
  unfold normalized
  rw [← pow_mul, mul_comm a, pow_mul, log_pow h, smul_comm]

theorem exp_cover (he : e ≠ 0) (h : (x^e-1)^n=0) :
    (IsNilpotent.exp (normalized n e x))^e = x^e := by
  rw [← exp_scale (normalized_nil h), rescale he, exp_log h, add_sub_cancel]

end SharpPeriods.AdmissibleLog
