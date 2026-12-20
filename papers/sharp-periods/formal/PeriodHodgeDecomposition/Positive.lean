module

public import PeriodHodgeDecomposition.Gram

@[expose] public section

/-!
# Hodge–Riemann positivity gives the positive definite Hodge metric
-/

noncomputable section

open Set Filter Function Module Matrix SharpPeriods.Exponential
open scoped Classical Topology Matrix.Norms.Operator ComplexOrder

namespace SharpPeriods.Hodge.Decomposition

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {n d : ℕ}

namespace Pure
variable (D : Pure V n)
variable (E : Vec d ≃ₗ[ℂ] V)

theorem coord_real (a : ℝ) (v : Vec d) : D.coord E (a • v) = (a:ℂ) • D.coord E v := by
  rw [← IsScalarTower.algebraMap_smul ℂ a v,map_smul]
  rfl

theorem action (a : ℕ → ℝ) (v : Vec d) (k : Fin (n+1)) :
    D.coord E (layers n (D.project E) a *ᵥ v) k = (a k.val:ℂ) • D.coord E v k := by
  simp only [layers,add_mulVec,smul_mulVec,one_mulVec,sum_mulVec,map_add,map_sum,
    coord_real,act,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,mask_at]
  have he : ∑ i ∈ Finset.range n, (↑(a (i+1)-a i):ℂ) • (if i+1 ≤ k.val then D.coord E v k else 0) =
      ∑ i ∈ Finset.range k.val, (↑(a (i+1)-a i):ℂ) • D.coord E v k := by
    rw [← Finset.sum_subset (Finset.range_mono (Nat.le_of_lt_succ k.isLt))]
    · exact Finset.sum_congr rfl fun i hi => by simp [Finset.mem_range.mp hi]
    · intro i _ hi
      simp only [Finset.mem_range] at hi
      simp [hi]
  rw [he,← Finset.sum_smul,← Complex.ofReal_sum,Finset.sum_range_sub,← add_smul,← Complex.ofReal_add,
    add_sub_cancel]

theorem definite : (D.matrix E * layers n (D.project E) parity).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · rw [IsHermitian,conjTranspose_mul,D.hermitian]
    exact adj_layers _ _ (fun i _ => D.adjoint E i)
  intro v hv
  rw [← mulVec_mulVec]
  change 0 < gram (D.matrix E) v _
  rw [D.gram_eq,← D.coord_back E,← D.coord_back E,D.pairing]
  simp only [action,Submodule.coe_smul,map_smul,smul_eq_mul]
  let x := D.coord E v
  have hp (i) (hi : x i ≠ 0) : 0 < (parity i.val:ℂ) * D.Q (x i) (x i) :=
    D.sign i _ (x i).property (fun e => hi (Subtype.ext e))
  change 0 < ∑ i, (parity i.val:ℂ) * D.Q (x i) (x i)
  refine Finset.sum_pos' (fun i _ => ?_) ?_
  · by_cases h : x i = 0
    · simp [h]
    · exact (hp i h).le
  · have hn : x ≠ 0 := (map_ne_zero_iff _ (D.coord E).injective).mpr hv
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    exact ⟨i,Finset.mem_univ _,hp i hi⟩

theorem polarized : Polarized n (D.matrix E) (D.project E) where
  first := by
    apply matrix_ext; intro v
    apply (D.coord E).injective
    simp only [act,one_mulVec]
    funext i; simp [mask_at]
  last := by
    apply matrix_ext; intro v
    apply (D.coord E).injective
    simp only [act,zero_mulVec,map_zero]
    funext i; simp [mask_at,i.isLt.not_ge]
  nested i j h _ := fixed_matrix fun v => (D.coord E).injective (by rw [act,act,D.nested h])
  orth j _ := D.adjoint E j
  pos := D.definite E

end Pure

end SharpPeriods.Hodge.Decomposition
