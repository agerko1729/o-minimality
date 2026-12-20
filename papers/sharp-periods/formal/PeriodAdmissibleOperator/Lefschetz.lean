module

public import PeriodAdmissibleOperator.Nilpotent
public import PeriodAdmissibleOperator.Perturb

@[expose] public section

/-!
# Equivalence of the log and difference tests on the same filtration
-/

noncomputable section

namespace SharpPeriods.AdmissibleOperator

open Set Function

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

open RelativeMonodromy (Relative Stable upper lower)

variable {l : ℕ} {W : Fin (l+1) → Submodule K V} {c : Fin l → ℤ}
  {H : ℤ → Submodule K V} {A B : Module.End K V} {q : K}

theorem polynomial (e : Relative A W c H) (b : ℕ → K) (n : ℕ) (hb : b 0 ≠ 0) :
    Relative (value A b n) W c H :=
  perturb e hb (leading b n e.monotone e.move) fun i => inside A b n (W i) (e.stable i)

variable [CharZero K] {n e : ℕ}

/-- The shift and both graded isomorphism conditions hold for exactly
the same filtration before and after taking the finite logarithm. -/
theorem log_iff (h : A^n=0) : Relative (log n A) W c H ↔ Relative A W c H := by
  constructor
  · intro g
    rw [← recover h]
    exact polynomial g _ _ (by simp)
  intro g
  rw [log_value h]
  exact polynomial g _ _ (by simp)

theorem monodromy_iff (he : e≠0) (h : (A^e-1)^n=0) :
    Relative (monodromy n e A) W c H ↔ Relative (A^e-1) W c H :=
  (scaled (inv_ne_zero (Nat.cast_ne_zero.mpr he))).trans (log_iff h)

/-- Positive ramification and a different denominator leave the same
relative monodromy filtration. -/
theorem ramify {a m b : ℕ} (he : e≠0) (hb : b≠0) (ha : a≠0)
    (h : (A^e-1)^n=0) (g : ((A^a)^b-1)^m=0) :
    Relative (monodromy m b (A^a)) W c H ↔ Relative (monodromy n e A) W c H := by
  let _ : Algebra ℚ (Module.End K V) := rat
  have hp : ((A^a)^e-1)^n=0 := by
    rw [← pow_mul,mul_comm a,pow_mul]
    exact AdmissibleLog.power_nil h a
  rw [independent hb he g hp,cover h a,scaled (Nat.cast_ne_zero.mpr ha)]

theorem reverse (h : (A^e-1)^n=0) (hi : B*A=1) :
    Relative (monodromy n e B) W c H ↔ Relative (monodromy n e A) W c H := by
  rw [(inverse h hi).2, ← neg_one_smul K]
  exact scaled (neg_ne_zero.mpr one_ne_zero)

end SharpPeriods.AdmissibleOperator
