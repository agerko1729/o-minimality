module

public import PeriodHodge.Flag

@[expose] public section

/-!
# Neighboring Hodge layers and the derivative of the grading
-/

noncomputable section

open Set Filter Matrix Complex SharpPeriods.Exponential
open scoped Matrix.Norms.Operator ComplexOrder Topology

namespace SharpPeriods.Hodge

namespace Flag

variable {U : Set ℂ} {r n : ℕ} (F : Flag U r n) {z : ℂ} (hz : z ∈ U)

/-- The component lowering the layer `k+1` to `k`. -/
abbrev arrow (k : ℕ) := dz (F.P (k+1))

include hz

theorem smooth_operator (a : ℕ → ℝ) : Smooth (F.operator a) z :=
  smooth_layers (fun _ hi => F.smooth z hz _ (hi.trans (Nat.le_succ n))) a

theorem adj_operator (a : ℕ → ℝ) : Adjoint F.Q (F.operator a z) (F.operator a z) :=
  adj_layers _ _ (fun _ hi => F.orth z hz _ (hi.trans (Nat.le_succ n)))

theorem commute_operator (a b : ℕ → ℝ) :
    F.operator a z * F.operator b z = F.operator b z * F.operator a z := by
  apply layers_intertwine
  intro i hi
  symm
  apply layers_intertwine
  exact fun j hj => F.commute hz (hi.trans (Nat.le_succ n)) (hj.trans (Nat.le_succ n))

theorem dz_operator (a : ℕ → ℝ) : dz (F.operator a) z =
    ∑ i ∈ Finset.range n, (a (i+1) - a i) • F.arrow i z :=
  w_layers (fun _ hi => F.smooth z hz _ (hi.trans (Nat.le_succ n))) a (-I)

theorem dz_G : dz F.G z = ∑ i ∈ Finset.range n, F.arrow i z := by
  rw [G, F.dz_operator hz]
  simp [index]

variable {k : ℕ}

theorem arrow_left (a : ℕ → ℝ) (hk : k < n) :
    F.operator a z * F.arrow k z = a k • F.arrow k z := by
  apply layers_left _ a hk.le
  · intro i hi
    have h : F.P k z * F.arrow k z = F.arrow k z := F.target hz hk.le
    rw [← h, ← mul_assoc, F.nested z hz i k hi (by omega)]
  · intro i hi hin
    change F.P i z * dz (F.P (k+1)) z = 0
    rw [← F.reverse hz (show k+1 ≤ i from hi) (by omega), mul_assoc, F.off_diagonal hz (by omega),
      mul_zero]

theorem arrow_right (a : ℕ → ℝ) (hk : k < n) :
    F.arrow k z * F.operator a z = a (k+1) • F.arrow k z := by
  apply layers_right _ a (show k+1 ≤ n from hk)
  · intro i hi
    have h : F.arrow k z * F.P (k+1) z = F.arrow k z := F.source hz (by omega)
    rw [← h, mul_assoc, F.reverse hz hi (by omega)]
  · intro i hi hin
    change dz (F.P (k+1)) z * F.P i z = 0
    rw [← F.nested z hz (k+1+1) i hi (by omega), ← mul_assoc, F.deeper hz hk, zero_mul]

/-- Every function of the Hodge index differentiates by commutator
with the same lowering operator. -/
theorem dz_eq_bracket (a : ℕ → ℝ) :
    dz (F.operator a) z = bracket (dz F.G z) (F.operator a z) := by
  rw [F.dz_operator hz, F.dz_G hz, bracket, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [F.arrow_left hz a (Finset.mem_range.mp hi), F.arrow_right hz a (Finset.mem_range.mp hi), sub_smul]

theorem flips : dz F.G z * F.J z = -(F.J z * dz F.G z) := by
  rw [F.dz_G hz, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  unfold J
  rw [F.arrow_left hz parity (Finset.mem_range.mp hi), F.arrow_right hz parity (Finset.mem_range.mp hi)]
  simp [parity, pow_succ]

end Flag

end SharpPeriods.Hodge
