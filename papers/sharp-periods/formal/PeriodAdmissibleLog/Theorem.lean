module

public import PeriodAdmissibleLog.Canonical

@[expose] public section

/-!
# Canonical nilpotent logarithms in rational algebras
-/

noncomputable section

namespace SharpPeriods.AdmissibleLog

open scoped BigOperators

variable {A : Type*} [Ring A] [Algebra ℚ A]

structure Result (x : A) (n e : ℕ) : Prop where
  nilpotent : (normalized n e x)^n=0
  finite : (finitePart n e x)^e=1
  unipotent : (AdmissibleLog.unipotent n e x-1)^n=0
  product : finitePart n e x * AdmissibleLog.unipotent n e x = x ∧
    AdmissibleLog.unipotent n e x * finitePart n e x = x
  logarithm : normalized n e x = log n (AdmissibleLog.unipotent n e x-1)
  unique : ∀ (y z : A) (m b : ℕ), y*z=x → Commute y z → b ≠ 0 → y^b=1 → (z-1)^m=0 →
    normalized n e x = log m (z-1) ∧ finitePart n e x = y ∧ AdmissibleLog.unipotent n e x = z
  common : ∀ m b, b ≠ 0 → (x^b-1)^m=0 → normalized n e x = normalized m b x
  ramify : ∀ a : ℕ, normalized n e (x^a) = (a : ℚ) • normalized n e x
  inverse : ∀ y : A, y*x=1 → (y^e-1)^n=0 ∧ normalized n e y = -normalized n e x

theorem result {x : A} {n e : ℕ} (he : e ≠ 0) (h : (x^e-1)^n=0) : Result x n e :=
  ⟨normalized_nil h,finite_order he h,unipotent_nil h,factors h,(unipotent_log h).symm,
    fun _ _ _ _ => decomposition he h,fun _ _ hb g => independent he hb h g,cover h,fun _ => inverse h⟩

def Claims : Prop :=
  ∀ (A : Type) [Ring A] [Algebra ℚ A] (x : A) (n : ℕ),
    (x^n=0 → (log n x)^n=0 ∧
      (∑ j ∈ Finset.range n, (j.factorial : ℚ)⁻¹ • (log n x)^j) = 1+x ∧
      log n (IsNilpotent.exp x-1) = x) ∧
    ∀ e : ℕ, e ≠ 0 → (x^e-1)^n=0 → Result x n e

theorem verified : Claims := fun _ _ _ _ _ =>
  ⟨fun h => ⟨log_nil h,exp_log_sum h,log_exp h⟩,fun _ => result⟩

end SharpPeriods.AdmissibleLog
