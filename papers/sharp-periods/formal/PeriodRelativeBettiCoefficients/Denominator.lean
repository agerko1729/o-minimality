module

public import PeriodRelativeBettiScalar

@[expose] public section

/-!
# Recovering the rational structure by clearing integral denominators
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Coefficients

open scoped BigOperators

open Set

variable {V : Type*} [AddCommGroup V] [Module ℚ V] (L : Submodule ℤ V)

/-- Positive denominators on the image of integral cohomology. -/
def fractions : Submodule ℚ V where
  carrier := {v | ∃ n : ℕ, 0 < n ∧ n • v ∈ L}
  zero_mem' := ⟨1,by decide,by simp⟩
  add_mem' := by
    rintro x y ⟨m,hm,hx⟩ ⟨n,hn,hy⟩
    refine ⟨n*m,Nat.mul_pos hn hm,?_⟩
    rw [smul_add,mul_smul,mul_comm n m,mul_smul]
    exact L.add_mem (L.nsmul_mem hx n) (L.nsmul_mem hy m)
  smul_mem' := by
    rintro c x ⟨n,hn,hx⟩
    have h : (c.den:ℚ)*c = c.num := by
      conv_lhs => rhs; rw [← Rat.num_div_den c]
      exact mul_div_cancel₀ _ (by exact_mod_cast c.den_nz)
    refine ⟨c.den*n,Nat.mul_pos c.den_pos hn,?_⟩
    rw [mul_smul,smul_comm n,← Nat.cast_smul_eq_nsmul ℚ,← mul_smul,h,Int.cast_smul_eq_zsmul]
    exact L.smul_mem _ hx

theorem fractions_eq : fractions L = Submodule.span ℚ (L : Set V) := by
  refine le_antisymm ?_ (Submodule.span_le.mpr fun x hx => ⟨1,by decide,by simpa⟩)
  rintro x ⟨n,hn,hx⟩
  let A := Submodule.span ℚ (L : Set V)
  have hu : (n : ℚ) • x ∈ A := by
    rw [Nat.cast_smul_eq_nsmul]
    exact Submodule.subset_span hx
  exact (A.smul_mem_iff (show (n:ℚ) ≠ 0 by exact_mod_cast Nat.ne_of_gt hn)).mp hu

variable (P : TopPair.{0}) (k : ℕ)

theorem values_iff [Module.Finite ℤ (HZ P k)] (v : Cohomology P k) :
    v ∈ (Scalar.embedding P k).range ↔ ∃ n : ℕ, 0 < n ∧ n • v ∈ lattice P k := by
  let A := (includeClass P k).range.toIntSubmodule
  have ha : (A : Set (Cohomology P k)) = lattice P k := image_lattice P k
  rw [← Scalar.rational_span,← ha,← fractions_eq]
  rfl

end SharpPeriods.RelativeBetti.Coefficients
