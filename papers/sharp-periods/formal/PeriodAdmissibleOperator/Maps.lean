module

public import PeriodAdmissibleOperator.Rational
public import PeriodRelativeMonodromy

@[expose] public section

/-!
# Rational and complex coefficients give compatible monodromy logarithms
-/

noncomputable section

namespace SharpPeriods.AdmissibleOperator

open Set Function

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

variable [CharZero K] {L Z : Type} [Field L] [CharZero L] [AddCommGroup Z] [Module L Z]
  {A : Module.End K V} {B : Module.End L Z} (f : V →+ Z) (t : ∀ v,B (f v)=f (A v))

theorem coefficient (j : ℕ) :
    (((-1 : ℚ)^j / (j+1) : ℚ):K) = (-1:K)^j / (j+1) := by
  rw [Rat.cast_div, Rat.cast_pow, Rat.cast_neg, Rat.cast_one, Rat.cast_add, Rat.cast_natCast, Rat.cast_one]

include t

theorem logs (n : ℕ) (v : V) : log n B (f v) = f (log n A v) := by
  simp only [log,LinearMap.sum_apply,LinearMap.smul_apply,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [RelativeMonodromy.commute A B f t,← coefficient (K:=K),← coefficient (K:=L),
    map_ratCast_smul f K L]

theorem maps (n e : ℕ) (v : V) : monodromy n e B (f v) = f (monodromy n e A v) := by
  have s (x : V) : (B^e-1) (f x) = f ((A^e-1) x) := by
    simp [RelativeMonodromy.commute A B f t]
  rw [monodromy,monodromy,LinearMap.smul_apply,LinearMap.smul_apply,logs f s]
  simpa using (map_ratCast_smul f K L ((e:ℚ)⁻¹) (log n (A^e-1) v)).symm

end SharpPeriods.AdmissibleOperator
