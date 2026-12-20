module

public import PeriodSpecializationEtale.Cut

@[expose] public section

/-!
# A normal derivative makes the equation a non-zero-divisor
-/

namespace SharpPeriods.SpecializationEtale

open KaehlerDifferential Function

set_option autoImplicit false

noncomputable section

variable {k A : Type} [Field k] [CharZero k] [CommRing A] [Algebra k A] [IsNoetherianRing A]
  (g : A)

def killed : ℕ →o Ideal A where
  toFun n := LinearMap.ker (g^n • (LinearMap.id : A →ₗ[A] A))
  monotone' := monotone_nat_of_le_succ fun n x hx => by
    change g^n*x = 0 at hx
    change g^(n+1)*x = 0
    rw [pow_succ',mul_assoc,hx,mul_zero]

variable (d : Derivation k A A) (hd : d g = 1)

include hd in
omit [CharZero k] [IsNoetherianRing A] in
theorem differentiate {n : ℕ} {x : A} (hx : g^(n+1)*x = 0) :
    g^(n+1) * d x + ((n+1:ℕ) : A) * (g^n*x) = 0 := by
  have h := congrArg d hx
  rw [d.leibniz,d.leibniz_pow,Nat.add_sub_cancel,hd,map_zero] at h
  simp only [smul_eq_mul,mul_one,nsmul_eq_mul] at h
  rw [mul_left_comm x,mul_comm x] at h
  exact h

include hd in
omit [IsNoetherianRing A] in
theorem descend_killed (n : ℕ) (h : killed g (n+2) ≤ killed g (n+1)) :
    killed g (n+1) ≤ killed g n := by
  intro x hx
  change g^(n+1)*x = 0 at hx
  have he := differentiate g d hd hx
  have hz : d x ∈ killed g (n+2) := by
    change g^(n+1+1)*d x = 0
    rw [pow_succ',mul_assoc,eq_neg_of_add_eq_zero_left he,mul_neg,
      mul_left_comm g,← mul_assoc g,← pow_succ',hx,mul_zero,neg_zero]
  have hv : g^(n+1)*d x = 0 := h hz
  rw [hv,zero_add] at he
  have hu : IsUnit ((n+1:ℕ):A) := by
    rw [← map_natCast (algebraMap k A)]
    exact IsUnit.map _ (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)))
  exact hu.mul_right_eq_zero.mp he

include hd in
theorem cartier : g ∈ nonZeroDivisors A := by
  obtain ⟨m,hm⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance (killed g)
  have hz : ∀ n : ℕ, killed g (n+1) ≤ killed g n → killed g 1 ≤ killed g 0 := by
    intro n hn
    induction n with
    | zero => exact hn
    | succ n ih => exact ih (descend_killed g d hd n hn)
  have hh := hz m (hm (m+1) (Nat.le_succ _)).ge
  apply mem_nonZeroDivisors_iff_right.mpr
  intro x hx
  have he : g^0*x = 0 := hh (show g^1*x = 0 by simpa [mul_comm] using hx)
  simpa only [pow_zero,one_mul] using he

end
end SharpPeriods.SpecializationEtale
