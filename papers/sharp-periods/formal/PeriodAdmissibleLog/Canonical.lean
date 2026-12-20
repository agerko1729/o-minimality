module

public import PeriodAdmissibleLog.Factors

@[expose] public section

/-!
# Uniqueness of the commuting finite and unipotent factors
-/

noncomputable section

namespace SharpPeriods.AdmissibleLog

open scoped BigOperators

variable {A : Type*} [Ring A] [Algebra ℚ A]

variable {x y z : A} {n e m b : ℕ}

/-- Any commuting factorization into a finite-order element and a
unipotent element gives the same logarithm and the same two factors. -/
theorem decomposition (he : e ≠ 0) (h : (x^e-1)^n=0) (f : y*z=x) (c : Commute y z)
    (hb : b ≠ 0) (hy : y^b=1) (hz : (z-1)^m=0) :
    normalized n e x = log m (z-1) ∧ finitePart n e x = y ∧ unipotent n e x = z := by
  have t : x^b=z^b := by rw [← f,c.mul_pow,hy,one_mul]
  have g : (x^b-1)^m=0 := t.symm ▸ power_nil hz b
  have u : normalized n e x = log m (z-1) := by
    rw [independent he hb h g,normalized,t,log_pow hz,smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hb),one_smul]
  have w : unipotent n e x = z := by rw [unipotent,u,exp_log hz,add_sub_cancel]
  have i : IsUnit (unipotent n e x) := IsNilpotent.isUnit_exp ⟨n,normalized_nil h⟩
  refine ⟨u,i.mul_right_cancel ?_,w⟩
  rw [(factors h).1,w,f]

theorem inverse (h : (x^e-1)^n=0) (f : y*x=1) :
    (y^e-1)^n=0 ∧ normalized n e y = -normalized n e x := by
  have t (j : ℕ) : y^j*x^j=1 := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ y,pow_succ' x,mul_assoc,← mul_assoc y x,f,one_mul,ih]
  refine ⟨inverse_nil h (t e),?_⟩
  rw [normalized,normalized,log_inv h (t e),smul_neg]

end SharpPeriods.AdmissibleLog
