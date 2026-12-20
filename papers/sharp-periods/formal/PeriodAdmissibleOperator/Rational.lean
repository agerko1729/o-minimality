module

public import PeriodAdmissibleOperator.Polynomial
public import PeriodAdmissibleLog
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Data.Rat.Cast.Lemmas

@[expose] public section

/-!
# The same rational logarithm in any coefficient field of characteristic zero
-/

noncomputable section

namespace SharpPeriods.AdmissibleOperator

open Set Function

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

open scoped BigOperators

variable [CharZero K]

def log (n : ℕ) (A : Module.End K V) :=
  ∑ j ∈ Finset.range n, ((-1 : K)^j / (j+1)) • A^(j+1)

/-- The logarithm per turn over the coefficient field of the local system. -/
def monodromy (n e : ℕ) (T : Module.End K V) :=
  (e : K)⁻¹ • log n (T^e-1)

abbrev rat := Algebra.restrictScalars ℚ K (Module.End K V)

variable [Algebra ℚ (Module.End K V)]

theorem coeff (q : ℚ) (A : Module.End K V) : (q:K) • A = q • A := by
  have e : algebraMap ℚ (Module.End K V) =
      (algebraMap K (Module.End K V)).comp (algebraMap ℚ K) := Subsingleton.elim _ _
  let : IsScalarTower ℚ K (Module.End K V) := IsScalarTower.of_algebraMap_eq (R:=ℚ) (S:=K) (A:=Module.End K V) (DFunLike.congr_fun e)
  exact Rat.cast_smul_eq_qsmul K q A

theorem log_eq (n : ℕ) (A : Module.End K V) : log n A = AdmissibleLog.log n A := by
  apply Finset.sum_congr rfl
  intro i _
  rw [← coeff]
  rw [Rat.cast_div, Rat.cast_pow, Rat.cast_neg, Rat.cast_one, Rat.cast_add, Rat.cast_natCast, Rat.cast_one]

theorem normalized (n e : ℕ) (T : Module.End K V) :
    monodromy n e T = AdmissibleLog.normalized n e T := by
  rw [monodromy, AdmissibleLog.normalized, log_eq, ← coeff]
  push_cast
  rfl

theorem exp_value {A : Module.End K V} {n : ℕ} (h : A^n=0) :
    IsNilpotent.exp A-1 = value A (fun j => ((j+1).factorial : K)⁻¹) n := by
  rw [IsNilpotent.exp_eq_sum (pow_eq_zero_of_le (show n ≤ (n+1)+1 by omega) h),
    Finset.sum_range_succ']
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, pow_zero, add_sub_cancel_right]
  apply Finset.sum_congr rfl
  intro j _
  rw [← coeff]
  push_cast
  rfl

end SharpPeriods.AdmissibleOperator
