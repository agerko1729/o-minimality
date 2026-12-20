module

public import PeriodHodgeDecomposition.Pure

@[expose] public section

/-!
# The descending filtration and its orthogonal projectors
-/

noncomputable section

open Set Filter Function Module Matrix SharpPeriods.Exponential
open scoped Classical Topology Matrix.Norms.Operator ComplexOrder

namespace SharpPeriods.Hodge.Decomposition

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {n d : ℕ}

namespace Pure
variable (D : Pure V n)

def tail (j : ℕ) := ⨆ (i : Fin (n+1)) (_ : j ≤ i.val), D.H i

def mask (j : ℕ) : D.Parts →ₗ[ℂ] D.Parts where
  toFun a i := if j ≤ i.val then a i else 0
  map_add' _ _ := by funext i; by_cases h : j ≤ i.val <;> simp [h]
  map_smul' _ _ := by funext i; by_cases h : j ≤ i.val <;> simp [h]

theorem mask_at (j : ℕ) (a : D.Parts) (i : Fin (n+1)) :
    D.mask j a i = if j ≤ i.val then a i else 0 := rfl

theorem nested {j k : ℕ} (h : j ≤ k) (a : D.Parts) : D.mask j (D.mask k a) = D.mask k a := by
  funext i
  by_cases e : k ≤ i.val
  · simp [mask_at,e,h.trans e]
  · simp [mask_at,e]

theorem in_tail (j : ℕ) (a : D.Parts) : D.total (D.mask j a) ∈ D.tail j := by
  change ∑ i, (D.mask j a i).val ∈ D.tail j
  apply Submodule.sum_mem
  intro i _
  rw [mask_at]
  split
  · rename_i h
    exact (show D.H i ≤ D.tail j from le_iSup₂ (f := fun i (_ : j ≤ i.val) => D.H i) i h) (a i).property
  · exact (D.tail j).zero_mem

theorem fixed (j : ℕ) (a : D.Parts) : D.mask j a = a ↔ D.total a ∈ D.tail j := by
  refine ⟨fun h => h ▸ D.in_tail j a,fun h => ?_⟩
  have he : D.tail j ≤ (D.sum.comp (D.mask j)).range := by
    refine iSup_le fun i => iSup_le fun hi x hx => ?_
    let b : D.Parts := Pi.single i ⟨x,hx⟩
    have hb : D.mask j b = b := by
      funext k
      by_cases e : k = i
      · subst k; simp [mask_at,hi]
      · simp [mask_at,b,e]
    exact ⟨b,by rw [LinearMap.comp_apply,hb]; exact D.single _ _⟩
  obtain ⟨b,hb⟩ := he h
  rw [← D.inj hb,D.nested le_rfl]

theorem adj (j : ℕ) (a b : D.Parts) :
    D.Q (D.total (D.mask j a)) (D.total b) = D.Q (D.total a) (D.total (D.mask j b)) := by
  rw [D.pairing,D.pairing]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : j ≤ i.val <;> simp [mask_at,h]

end Pure

end SharpPeriods.Hodge.Decomposition
