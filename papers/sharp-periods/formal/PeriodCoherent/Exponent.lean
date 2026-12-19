module

public import PeriodCoherent.Sections

@[expose] public section

/-!
# The monomial denominator on a projective intersection
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Coherent

open scoped BigOperators

open Finset Koszul MvPolynomial

variable {ι A : Type*} [CommRing A]

def exponent (S : Finset ι) (t : ℕ) : ι →₀ ℕ := ∑ i ∈ S, Finsupp.single i t

theorem exponent_degree (S : Finset ι) (t : ℕ) : (exponent S t).degree = t*S.card := by
  simp [exponent,map_sum,Finsupp.degree_single,mul_comm]

theorem exponent_apply [DecidableEq ι] (S : Finset ι) (t : ℕ) (i : ι) :
    exponent S t i = if i ∈ S then t else 0 := by
  simp [exponent,Finsupp.single_apply]

theorem mon_pow (S : Finset ι) (t : ℕ) :
    mon A S ^ t = monomial (exponent S t) 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [mon,prodAt,exponent]
  | insert i S hi ih =>
    have ht : mon A (insert i S) = X i * mon A S := prod_insert hi
    have he : exponent (insert i S) t = Finsupp.single i t + exponent S t := sum_insert hi
    rw [ht,mul_pow,ih,X_pow_eq_monomial,monomial_mul_monomial,one_mul,he]

/-- The total deficit controls the deficit in every coordinate. -/
theorem deficit [Fintype ι] (u : ι →₀ ℕ) (k t : ℕ)
    (hk : ∀ i, u i ≤ k) (h : k * Fintype.card ι ≤ u.degree + t) (i : ι) : k - t ≤ u i := by
  have he : ∑ j, (k - u j) = k * Fintype.card ι - u.degree := by
    rw [sum_tsub_distrib _ (fun j _ => hk j),Finsupp.degree_eq_sum]
    simp [mul_comm]
  have hi : k - u i ≤ ∑ j, (k - u j) := single_le_sum (fun j _ => Nat.zero_le (k-u j)) (mem_univ i)
  rw [he] at hi
  omega

end SharpPeriods.Coherent
