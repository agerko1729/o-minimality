module

public import Mathlib.RingTheory.Nilpotent.Exp

@[expose] public section

/-!
# The logarithm of a unipotent operator
-/

noncomputable section

namespace SharpPeriods.AdmissibleLog

open scoped BigOperators

variable {A : Type*} [Ring A] [Algebra ℚ A]

/-- If `x^n=0`, this finite polynomial is the logarithm of `1+x`.
The top degree `n` allows the zero algebra and `n=0`. -/
def log (n : ℕ) (x : A) : A :=
  ∑ j ∈ Finset.range n, ((-1 : ℚ)^j / (j+1)) • x^(j+1)

theorem log_succ (n : ℕ) (x : A) :
    log (n+1) x = log n x + ((-1 : ℚ)^n / (n+1)) • x^(n+1) :=
  Finset.sum_range_succ _ _

theorem map_log {B : Type*} [Ring B] [Algebra ℚ B] (f : A →ₐ[ℚ] B) (n : ℕ) (x : A) :
    f (log n x) = log n (f x) := by
  simp only [log, map_sum, map_smul, map_pow]

/-- The polynomial is independent of the chosen bound on nilpotence. -/
theorem log_eq {x : A} {m n : ℕ} (hm : x^m=0) (hn : x^n=0) :
    log m x = log n x := by
  have step (i j : ℕ) (hi : x^i=0) (h : i ≤ j) : log i x = log j x := by
    unfold log
    refine Finset.sum_subset (Finset.range_mono h) fun a _ ha => ?_
    rw [Finset.mem_range] at ha
    rw [pow_eq_zero_of_le (show i ≤ a+1 by omega) hi, smul_zero]
  rcases le_total m n with h|h
  · exact step _ _ hm h
  · exact (step _ _ hn h).symm

end SharpPeriods.AdmissibleLog
