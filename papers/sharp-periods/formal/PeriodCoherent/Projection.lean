module

public import PeriodCoherent.Degree

@[expose] public section

/-!
# Projection to one integer degree commutes with homogeneous multiplication
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Coherent

open scoped BigOperators

open Finset Koszul MvPolynomial

variable {ι A : Type*} [CommRing A]

def cut (c : ℤ) : Poly ι A →ₗ[A] Poly ι A :=
  if 0 ≤ c then homogeneousComponent c.toNat else 0

theorem cut_mem (c : ℤ) (x : Poly ι A) : cut c x ∈ forms ι A c := by
  unfold cut forms
  split
  · exact homogeneousComponent_isHomogeneous _ _
  · exact Submodule.zero_mem _

theorem cut_coeff (c : ℤ) (x : Poly ι A) (u : ι →₀ ℕ) :
    (cut c x).coeff u = if (u.degree:ℤ) = c then x.coeff u else 0 := by
  unfold cut
  by_cases h : 0 ≤ c
  · rw [ite_eq_left h,coeff_homogeneousComponent]
    congr 1
    exact propext (by omega)
  · rw [ite_eq_right h,ite_eq_right (show (u.degree:ℤ) ≠ c by omega)]
    rfl

theorem cut_on {c : ℤ} {x : Poly ι A} (hx : x ∈ forms ι A c) (b : ℤ) :
    cut b x = if c = b then x else 0 := by
  ext u
  rw [cut_coeff]
  by_cases hu : x.coeff u = 0
  · split_ifs <;> simp [hu]
  rw [(mem_forms c x).mp hx u hu]
  split <;> rfl

theorem cut_self {c : ℤ} {x : Poly ι A} (hx : x ∈ forms ι A c) : cut c x = x := by
  simp [cut_on hx]

theorem cut_mul (b c : ℤ) (x : Poly ι A) {y : Poly ι A} (hy : y ∈ forms ι A c) :
    cut b (x*y) = cut (b-c) x * y := by
  induction x using MvPolynomial.induction_on' with
  | add x z hx hz => rw [add_mul,map_add,hx,hz,map_add,add_mul]
  | monomial u a =>
    have hm : monomial u a ∈ forms ι A (u.degree:ℤ) := by
      rw [forms_nat,mem_homogeneousSubmodule]
      exact isHomogeneous_monomial _ rfl
    rw [cut_on (forms_mul hm hy),cut_on hm]
    by_cases he : (u.degree:ℤ) + c = b
    · rw [ite_eq_left he,ite_eq_left (eq_sub_iff_add_eq.mpr he)]
    · rw [ite_eq_right he,ite_eq_right (mt eq_sub_iff_add_eq.mp he),zero_mul]

end SharpPeriods.Coherent
