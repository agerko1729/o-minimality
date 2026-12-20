module

public import Mathlib.RingTheory.PowerSeries.Log
public import Mathlib.RingTheory.PowerSeries.Trunc

@[expose] public section

/-!
# Evaluating formal power series at a nilpotent element
-/

noncomputable section

namespace SharpPeriods.AdmissibleLog

open scoped BigOperators

variable {A : Type*} [Ring A] [Algebra ℚ A]

open PowerSeries

variable {n : ℕ} {x : A}

theorem polynomial (h : x^n=0) (p : Polynomial ℚ) :
    Polynomial.aeval x (trunc n (p : PowerSeries ℚ)) = Polynomial.aeval x p := by
  have hd : Polynomial.X ^ n ∣ trunc n (p : PowerSeries ℚ) - p := by
    apply Polynomial.X_pow_dvd_iff.mpr
    intro i hi
    simp [coeff_trunc, hi]
  obtain ⟨q, he⟩ := hd
  apply sub_eq_zero.mp
  rw [← map_sub, he, map_mul, map_pow, Polynomial.aeval_X, h, zero_mul]

/-- Substitution at a nilpotent element, also for noncommutative target algebras. -/
def evaluate (h : x^n=0) : PowerSeries ℚ →ₐ[ℚ] A where
  toFun f := Polynomial.aeval x (trunc (n+1) f)
  map_one' := by simp
  map_zero' := by simp
  map_add' _ _ := by simp
  map_mul' f g := by
    rw [← trunc_trunc_mul_trunc, ← Polynomial.coe_mul,
      polynomial (pow_eq_zero_of_le (Nat.le_succ n) h), map_mul]
  commutes' r := by simp

theorem evaluate_X (h : x^n=0) : evaluate h X = x := by
  change Polynomial.aeval x (trunc (n+1) X) = x
  rw [← Polynomial.coe_X, polynomial (pow_eq_zero_of_le (Nat.le_succ n) h), Polynomial.aeval_X]

/-- Every algebra map sending the indeterminate to a nilpotent
element is forced to evaluate by a finite sum. -/
theorem terms (f : PowerSeries ℚ →ₐ[ℚ] A) (h : (f X)^n=0) (p : PowerSeries ℚ) :
    f p = ∑ i ∈ Finset.range n, coeff i p • (f X)^i := by
  have hd : X^n ∣ p - (trunc n p : PowerSeries ℚ) := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    simp [coeff_trunc, hi]
  obtain ⟨q, he⟩ := hd
  have hh : f p = f ((trunc n p : PowerSeries ℚ)) := by
    apply sub_eq_zero.mp
    rw [← map_sub, he, map_mul, map_pow, h, zero_mul]
  rw [hh]
  suffices ∀ m, f (trunc m p : PowerSeries ℚ) = ∑ i ∈ Finset.range m, coeff i p • (f X)^i from this n
  intro m
  induction m with
  | zero => simp [trunc_apply]
  | succ m ih =>
    rw [trunc_succ, Polynomial.coe_add, map_add, ih, Finset.sum_range_succ,
      Polynomial.coe_monomial, monomial_eq_C_mul_X_pow, ← smul_eq_C_mul, map_smul, map_pow]

theorem nil_value (f : PowerSeries ℚ →ₐ[ℚ] A) (h : (f X)^n=0) {p : PowerSeries ℚ}
    (hp : constantCoeff p = 0) : (f p)^n=0 := by
  obtain ⟨q,rfl⟩ := X_dvd_iff.mpr hp
  rw [← map_pow, mul_pow, map_mul, map_pow, h, zero_mul]

end SharpPeriods.AdmissibleLog
