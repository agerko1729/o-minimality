module

public import PeriodAdmissibleLog.Normalized

@[expose] public section

/-!
# The finite-order and unipotent factors of monodromy
-/

noncomputable section

namespace SharpPeriods.AdmissibleLog

open scoped BigOperators

variable {A : Type*} [Ring A] [Algebra ℚ A]

variable {x : A} {n e : ℕ}

theorem norm_comm (n e : ℕ) (x : A) : Commute x (normalized n e x) := by
  apply Commute.smul_right
  unfold log
  apply Commute.sum_right
  intro j _
  exact ((((Commute.refl x).pow_right e).sub_right (Commute.one_right _)).pow_right _).smul_right _

def unipotent (n e : ℕ) (x : A) := IsNilpotent.exp (normalized n e x)
def finitePart (n e : ℕ) (x : A) := x * IsNilpotent.exp (-normalized n e x)

theorem unipotent_nil (h : (x^e-1)^n=0) : (unipotent n e x-1)^n=0 :=
  exp_nil (normalized_nil h)

theorem unipotent_log (h : (x^e-1)^n=0) :
    log n (unipotent n e x-1) = normalized n e x :=
  log_exp (normalized_nil h)

theorem factors (h : (x^e-1)^n=0) :
    finitePart n e x * unipotent n e x = x ∧ unipotent n e x * finitePart n e x = x := by
  have hc : Commute (IsNilpotent.exp (normalized n e x)) x := by
    rw [IsNilpotent.exp_eq_sum (normalized_nil h)]
    apply Commute.sum_left
    intro j _
    exact ((norm_comm n e x).symm.pow_left j).smul_left _
  have a : IsNilpotent (normalized n e x) := ⟨n,normalized_nil h⟩
  unfold finitePart unipotent
  constructor
  · rw [mul_assoc, IsNilpotent.exp_neg_mul_exp_self a, mul_one]
  rw [← mul_assoc, hc.eq, mul_assoc, IsNilpotent.exp_mul_exp_neg_self a, mul_one]

theorem finite_order (he : e ≠ 0) (h : (x^e-1)^n=0) : (finitePart n e x)^e=1 := by
  have c : Commute (finitePart n e x) (unipotent n e x) := (factors h).1.trans (factors h).2.symm
  have p : (finitePart n e x)^e * (unipotent n e x)^e = (unipotent n e x)^e := by
    rw [← c.mul_pow, (factors h).1, unipotent, exp_cover he h]
  have i : IsUnit (unipotent n e x) := IsNilpotent.isUnit_exp ⟨n,normalized_nil h⟩
  exact (i.pow e).mul_right_cancel (p.trans (one_mul _).symm)

end SharpPeriods.AdmissibleLog
