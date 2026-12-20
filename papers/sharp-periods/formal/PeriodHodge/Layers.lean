module

public import PeriodHodge.Operations
public import PeriodHodge.Metric
import Mathlib.Tactic.Abel

@[expose] public section

/-!
# Linear combinations of projections of a decreasing filtration
-/

noncomputable section

open Set Filter Matrix Complex SharpPeriods.Exponential
open scoped Matrix.Norms.Operator ComplexOrder Topology

namespace SharpPeriods.Hodge

variable {r n : ℕ} {X : Mat r}

/-- If `P i` projects onto the i-th step of the filtration, this
operator acts on the k-th layer by the real scalar `a k`. -/
def layers (n : ℕ) (P : ℕ → Mat r) (a : ℕ → ℝ) :=
  a 0 • (1 : Mat r) + ∑ i ∈ Finset.range n, (a (i+1) - a i) • P (i+1)

private theorem cut_sum (P : ℕ → Mat r) (a : ℕ → ℝ) {k : ℕ} (hk : k ≤ n)
    (h₁ : ∀ i, i ≤ k → P i = X) (h₂ : ∀ i, k < i → i ≤ n → P i = 0) :
    a 0 • X + ∑ i ∈ Finset.range n, (a (i+1) - a i) • P (i+1) = a k • X := by
  have h : ∑ i ∈ Finset.range n, (a (i+1) - a i) • P (i+1) =
      ∑ i ∈ Finset.range k, (a (i+1) - a i) • X := by
    rw [← Finset.sum_subset (Finset.range_mono hk)]
    · exact Finset.sum_congr rfl fun i hi => by rw [h₁ _ (Finset.mem_range.mp hi)]
    · intro i hi hi'
      simp only [Finset.mem_range] at hi hi'
      rw [h₂ _ (by omega) hi, smul_zero]
  rw [h, ← Finset.sum_smul, Finset.sum_range_sub, ← add_smul, add_sub_cancel]

theorem layers_left (P : ℕ → Mat r) (a : ℕ → ℝ) {k : ℕ} (hk : k ≤ n)
    (h₁ : ∀ i, i ≤ k → P i * X = X) (h₂ : ∀ i, k < i → i ≤ n → P i * X = 0) :
    layers n P a * X = a k • X := by
  simp only [layers, add_mul, Finset.sum_mul, smul_mul_assoc, one_mul]
  exact cut_sum (fun i => P i * X) a hk h₁ h₂

theorem layers_right (P : ℕ → Mat r) (a : ℕ → ℝ) {k : ℕ} (hk : k ≤ n)
    (h₁ : ∀ i, i ≤ k → X * P i = X) (h₂ : ∀ i, k < i → i ≤ n → X * P i = 0) :
    X * layers n P a = a k • X := by
  simp only [layers, mul_add, Finset.mul_sum, mul_smul_comm, mul_one]
  exact cut_sum (fun i => X * P i) a hk h₁ h₂

theorem layers_intertwine (P Q : ℕ → Mat r) (a : ℕ → ℝ)
    (h : ∀ i, i ≤ n → X * P i = Q i * X) : X * layers n P a = layers n Q a * X := by
  simp only [layers, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, smul_mul_assoc, mul_smul_comm,
    mul_one, one_mul]
  congr 1
  exact Finset.sum_congr rfl fun i hi => by rw [h _ (Finset.mem_range.mp hi)]

theorem adj_layers (P : ℕ → Mat r) (a : ℕ → ℝ)
    (h : ∀ i, i ≤ n → Adjoint X (P i) (P i)) : Adjoint X (layers n P a) (layers n P a) := by
  have e : (layers n P a)ᴴ = layers n (fun i => (P i)ᴴ) a := by
    simp only [layers, conjTranspose_add, conjTranspose_sum, conjTranspose_smul, star_trivial, conjTranspose_one]
  unfold Adjoint
  rw [e]
  exact (layers_intertwine P _ a (fun i hi => (h i hi).symm)).symm

variable {P : ℕ → ℂ → Mat r} {z : ℂ}

theorem smooth_layers (hp : ∀ i, i ≤ n → Smooth (P i) z) (a : ℕ → ℝ) :
    Smooth (fun w => layers n (fun i => P i w) a) z :=
  contDiffAt_const.add (ContDiffAt.sum fun i hi => (hp (i+1) (Finset.mem_range.mp hi)).const_smul _)

private theorem d_layers (hp : ∀ i, i ≤ n → Smooth (P i) z) (a : ℕ → ℝ) (v : ℂ) :
    D v (fun w => layers n (fun i => P i w) a) z =
      ∑ i ∈ Finset.range n, (a (i+1) - a i) • D v (P (i+1)) z := by
  let B := fun i w => (a (i+1) - a i) • P (i+1) w
  have h (i) (hi : i ∈ Finset.range n) : Smooth (B i) z :=
    (hp (i+1) (Finset.mem_range.mp hi)).const_smul _
  change D v (fun w => a 0 • (1 : Mat r) + ∑ i ∈ Finset.range n, B i w) z = _
  rw [d_add _ (differentiableAt_const _) (Smooth.diff (ContDiffAt.sum h)), d_const, zero_add,
    D, fderiv_fun_sum (fun i hi => (h i hi).diff), _root_.sum_apply]
  apply Finset.sum_congr rfl
  intro i hi
  change fderiv ℝ ((a (i+1) - a i) • P (i+1)) z v = _
  exact congrArg (fun L : ℂ →L[ℝ] Mat r => L v)
    (fderiv_const_smul (hp (i+1) (Finset.mem_range.mp hi)).diff (a (i+1) - a i))

theorem w_layers (hp : ∀ i, i ≤ n → Smooth (P i) z) (a : ℕ → ℝ) (v : ℂ) :
    W v (fun w => layers n (fun i => P i w) a) z =
      ∑ i ∈ Finset.range n, (a (i+1) - a i) • W v (P (i+1)) z := by
  simp only [W, d_layers hp, Finset.smul_sum, ← Finset.sum_add_distrib, smul_add]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_comm v]

end SharpPeriods.Hodge
