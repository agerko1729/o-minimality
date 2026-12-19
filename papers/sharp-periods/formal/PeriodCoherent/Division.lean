module

public import PeriodCoherent.Degree
public import Mathlib.Algebra.MvPolynomial.Division

@[expose] public section

/-!
# Homogeneous monomial division and multiplication in disjoint variables
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Coherent

open scoped BigOperators

open Finset Koszul MvPolynomial

variable {ι A : Type*} [CommRing A]

def divide (u : ι →₀ ℕ) : Poly ι A →+ Poly ι A where
  toFun x := x.divMonomial u
  map_zero' := zero_divMonomial _
  map_add' _ _ := add_divMonomial _ _ _

theorem divide_mem (u : ι →₀ ℕ) {b : ℤ} {x : Poly ι A} (hx : x ∈ forms ι A b) :
    divide u x ∈ forms ι A (b - u.degree) := by
  refine (mem_forms _ _).mpr fun v hv => ?_
  have he := (mem_forms _ _).mp hx (u+v) hv
  rw [map_add] at he
  omega

theorem divide_self (i : ι) (k : ℕ) (x : Poly ι A) :
    divide (Finsupp.single i k) (X i ^ k * x) = x := by
  rw [X_pow_eq_monomial]
  exact divMonomial_monomial_mul _ _

theorem divide_other {i j : ι} (h : i ≠ j) (k : ℕ) (x : Poly ι A) :
    divide (Finsupp.single i k) (X j ^ k * x) = X j ^ k * divide (Finsupp.single i k) x := by
  classical
  let u := Finsupp.single i k
  let v := Finsupp.single j k
  rw [X_pow_eq_monomial]
  ext m
  change (monomial v 1 * x).coeff (u+m) = (monomial v 1 * x.divMonomial u).coeff m
  rw [coeff_monomial_mul',coeff_monomial_mul']
  have he : v ≤ u+m ↔ v ≤ m := by simp [u,v,Finsupp.single_le_iff,h]
  by_cases hm : v ≤ m
  · rw [ite_eq_left (he.mpr hm),ite_eq_left hm,coeff_divMonomial]
    rw [add_tsub_assoc_of_le hm _]
  · rw [ite_eq_right (mt he.mp hm),ite_eq_right hm]

theorem remainder (i : ι) (k : ℕ) (x : Poly ι A) :
    x - X i ^ k * divide (Finsupp.single i k) x = x.modMonomial (Finsupp.single i k) := by
  rw [X_pow_eq_monomial,sub_eq_iff_eq_add]
  exact (modMonomial_add_divMonomial _ _).symm

theorem remainder_support (i : ι) (k : ℕ) (x : Poly ι A) (v : ι →₀ ℕ)
    (h : (x.modMonomial (Finsupp.single i k)).coeff v ≠ 0) : x.coeff v ≠ 0 ∧ v i < k := by
  have ht : ¬ Finsupp.single i k ≤ v := fun he => h (coeff_modMonomial_of_le x he)
  rw [coeff_modMonomial_of_not_le x ht] at h
  exact ⟨h,lt_of_not_ge (mt Finsupp.single_le_iff.mpr ht)⟩

end SharpPeriods.Coherent
