module

public import PeriodKoszul.Coefficients
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

@[expose] public section

/-!
# Integer degrees and homogeneous polynomial components
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Coherent

open scoped BigOperators

open Finset Koszul MvPolynomial

variable {ι A : Type*} [CommRing A]

abbrev Poly (ι A : Type*) [CommRing A] := MvPolynomial ι A

variable (ι A) in
def forms (c : ℤ) : Submodule A (Poly ι A) :=
  if 0 ≤ c then homogeneousSubmodule ι A c.toNat else ⊥

@[simp] theorem forms_nat (n : ℕ) : forms ι A (n:ℤ) = homogeneousSubmodule ι A n := by simp [forms]

theorem mem_forms (c : ℤ) (x : Poly ι A) :
    x ∈ forms ι A c ↔ ∀ u : ι →₀ ℕ, x.coeff u ≠ 0 → (u.degree : ℤ) = c := by
  unfold forms
  split
  · rename_i h
    rw [mem_homogeneousSubmodule]
    simp only [IsHomogeneous,IsWeightedHomogeneous,Finsupp.degree_eq_weight_one]
    constructor
    · intro hx u hu
      rw [show (Finsupp.weight (fun _ : ι => (1:ℕ))) u = c.toNat from hx hu]
      omega
    · intro hx u hu
      change (Finsupp.weight (fun _ : ι => (1:ℕ))) u = c.toNat
      rw [← hx u hu,Int.toNat_natCast]
  · rename_i h
    rw [Submodule.mem_bot]
    constructor
    · rintro rfl
      simp
    · intro hx
      ext u
      change x.coeff u = 0
      by_contra hc
      have he := hx u hc
      omega

theorem forms_fg [Finite ι] (c : ℤ) : (forms ι A c).FG := by
  unfold forms
  split
  · exact homogeneousSubmodule_fg _ _ _
  · exact Submodule.fg_bot

theorem forms_mul {b c : ℤ} {x y : Poly ι A} (hx : x ∈ forms ι A b) (hy : y ∈ forms ι A c) :
    x*y ∈ forms ι A (b+c) := by
  rcases b with b|b <;> rcases c with c|c
  · change x*y ∈ forms ι A (↑(b+c):ℤ)
    rw [forms_nat]
    exact IsHomogeneous.mul (by simpa [forms] using hx) (by simpa [forms] using hy)
  · have he : y = 0 := by simpa [forms] using hy
    simp [he]
  all_goals
    have he : x = 0 := by simpa [forms] using hx
    simp [he]

theorem prod_forms (S : Finset ι) (k : ℕ) :
    prodAt (X : ι → Poly ι A) S ^ k ∈ forms ι A ((k*S.card:ℕ) : ℤ) := by
  rw [forms_nat,mem_homogeneousSubmodule,mul_comm]
  apply IsHomogeneous.pow
  simpa [prodAt] using IsHomogeneous.prod S (X : ι → Poly ι A) (fun _ => 1) (fun i _ => isHomogeneous_X A i)

theorem var_forms (i : ι) (k : ℕ) : X i ^ k ∈ forms ι A (k:ℤ) := by
  rw [forms_nat,mem_homogeneousSubmodule]
  exact isHomogeneous_X_pow i k

end SharpPeriods.Coherent
