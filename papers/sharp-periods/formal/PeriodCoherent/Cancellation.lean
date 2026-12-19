module

public import PeriodCoherent.Exponent
public import PeriodCoherent.Division

@[expose] public section

/-!
# Canceling a common monomial denominator when every supported exponent is large enough
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Coherent

open scoped BigOperators

open Finset Koszul MvPolynomial

variable {ι A : Type*} [CommRing A]

theorem cancel (u : ι →₀ ℕ) (x : Poly ι A) (h : ∀ v, x.coeff v ≠ 0 → u ≤ v) :
    monomial u 1 * divide u x = x := by
  have hz : x.modMonomial u = 0 := by
    ext v
    change (x.modMonomial u).coeff v = 0
    by_cases hv : u ≤ v
    · exact coeff_modMonomial_of_le _ hv
    rw [coeff_modMonomial_of_not_le _ hv]
    by_contra he
    exact hv (h v he)
  have ht := divMonomial_add_modMonomial x u
  rw [hz,add_zero] at ht
  exact ht

variable [Fintype ι] [LinearOrder ι]

theorem cancel_full (S : Finset ι) (k t : ℕ) (x : Poly ι A) (c : ℤ)
    (hx : x ∈ forms ι A (weightAt c k S)) (ht : -c ≤ t)
    (hn : ∀ v, x.coeff v ≠ 0 → ∀ i, i ∈ S ∧ v i < k) :
    mon A S ^ (k-t) * divide (exponent S (k-t)) x = x := by
  rw [mon_pow]
  refine cancel _ _ fun v hv => ?_
  have hm := hn v hv
  have he := (mem_forms _ _).mp hx v hv
  have hS : S = univ := eq_univ_of_forall fun i => (hm i).1
  have hs : k * Fintype.card ι ≤ v.degree + t := by
    rw [weightAt,hS,card_univ,← Nat.cast_mul] at he
    omega
  intro i
  rw [exponent_apply,ite_eq_left (hm i).1]
  exact deficit _ k t (fun a => (hm a).2.le) hs i

end SharpPeriods.Coherent
