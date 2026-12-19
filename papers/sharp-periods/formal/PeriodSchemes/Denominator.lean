module

public import PeriodSchemes.Finite

@[expose] public section

/-!
# A common denominator for every finite tuple on a principal localization
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Schemes

open Set CategoryTheory AlgebraicGeometry
open scoped Classical

variable {R : Type} [CommRing R] [Algebra ℂ R] (d : R)

/-- Clearing denominators with a positive exponent keeps the
same principal open, even for an empty tuple of functions. -/
theorem common_denominator {n : ℕ} (z : Fin n → Away d) :
    ∃ k : ℕ, 0 < k ∧ ∃ r : Fin n → R, ∀ x : window d, ∀ i,
      extend d x (z i) = x.val (r i) / x.val (d^k) := by
  choose j u hu using fun i => fraction d (z i)
  let k := Finset.univ.sup j + 1
  have hj (i) : j i ≤ k := (Finset.le_sup (Finset.mem_univ i)).trans (Nat.le_succ _)
  refine ⟨k,Nat.succ_pos _,fun i => u i * d^(k-j i),fun x i => ?_⟩
  have he := hu i x
  rw [map_mul,map_pow,map_pow,eq_div_iff (pow_ne_zero _ x.2),← he,mul_assoc,← pow_add,
    Nat.add_sub_of_le (hj i)]

theorem positive_window {k : ℕ} (hk : 0 < k) (x : Character R) :
    x (d^k) ≠ 0 ↔ x ∈ window d := by
  rw [map_pow]
  exact ⟨fun h h' => h (by rw [h',zero_pow (by omega)]),pow_ne_zero _⟩
end SharpPeriods.Schemes
