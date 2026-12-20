module

public import PeriodSchmidMatrix.Positive

@[expose] public section

/-! # Passage of orthogonal Hodge decompositions to the limit. -/

noncomputable section

open Set Filter Matrix Complex SharpPeriods.Exponential
open scoped Matrix.Norms.Operator ComplexOrder Topology ContDiff
namespace SharpPeriods.SchmidMatrix
open Hodge SchmidScale SchmidSplit
variable {r n : ℕ}

variable (d : Fin r → ℤ) (P : ℝ → Pieces r n) {l : Filter ℝ}
variable (E : Fin n → Mat r)
variable (h : ∀k,Tendsto (fun t => changeOp d ((P t).E k) t) l (𝓝 (E k)))

theorem change_op_mul (A B : Mat r) {t : ℝ} (ht : t≠0) :
    changeOp d A t * changeOp d B t = changeOp d (A*B) t := by
  simp only [changeOp,mul_assoc,←mul_assoc (dilation d t⁻¹) (dilation d t),
    inv_dilation d t ht,one_mul]

include h in
theorem collect [l.NeBot] (hl : l≤atTop) : ∃P' : Pieces r n,P'.E=E := by
  have ht : ∀ᶠt in l,t≠0 := (show ∀ᶠt in l,0<t from hl (eventually_gt_atTop 0)).mono
    fun _ p => p.ne'
  have a : ∑i,E i=1 := by
    refine tendsto_nhds_unique_of_eventuallyEq (tendsto_finsetSum Finset.univ fun i _ => h i)
      tendsto_const_nhds ?_
    filter_upwards [ht] with t b
    simp only [changeOp,←Finset.sum_mul,←Finset.mul_sum,Pieces.total,mul_one,dilation_inv d t b]
  have b (i j) : E i*E j= if i=j then E i else 0 := by
    split_ifs with e
    · refine tendsto_nhds_unique_of_eventuallyEq ((h i).mul (h j)) (h i) ?_
      filter_upwards [ht] with t p
      rw [change_op_mul _ _ _ p,Pieces.mul,ite_eq_left e]
    · refine tendsto_nhds_unique_of_eventuallyEq ((h i).mul (h j)) tendsto_const_nhds ?_
      filter_upwards [ht] with t p
      rw [change_op_mul _ _ _ p,Pieces.mul,ite_eq_right e,changeOp,mul_zero,zero_mul]
  exact ⟨⟨E,a,b⟩,rfl⟩

theorem diagonal_limit (P' : Pieces r n)
    (ht : ∀k,Tendsto (fun t => changeOp d ((P t).E k) t) l (𝓝 (P'.E k)))
    (w : Fin n → ℝ) :
    Tendsto (fun t => changeOp d ((P t).diagonal w) t) l (𝓝 (P'.diagonal w)) := by
  simpa only [changeOp,Pieces.diagonal,Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc]
    using tendsto_finsetSum Finset.univ (fun i _ => (ht i).const_smul (w i))

theorem adj_change {A Q : Mat r} {t : ℝ} (ht : t≠0) (h : Adjoint Q A A) :
    Adjoint (changeForm d Q t) (changeOp d A t) (changeOp d A t) := by
  unfold Adjoint
  rw [change_product _ _ _ _ ht]
  simp only [changeOp,changeForm,conjTranspose_mul,dilation_star,mul_assoc,
    ←mul_assoc (dilation d t) (dilation d t⁻¹),dilation_inv d t ht,one_mul]
  rw [←mul_assoc Aᴴ Q,h,mul_assoc]

theorem adj_limit [l.NeBot] {A Q : ℝ → Mat r} {A' Q' : Mat r}
    (ha : Tendsto A l (𝓝 A')) (hq : Tendsto Q l (𝓝 Q'))
    (he : ∀ᶠt in l,Adjoint (Q t) (A t) (A t)) : Adjoint Q' A' A' :=
  tendsto_nhds_unique_of_eventuallyEq ((star_limit ha).mul hq) (hq.mul ha) he

theorem adj_diag (P' : Pieces r n) (Q : Mat r)
    (h : ∀i,Adjoint Q (P'.E i) (P'.E i)) (w : Fin n → ℝ) :
    Adjoint Q (P'.diagonal w) (P'.diagonal w) := by
  unfold Adjoint at *
  simp [Pieces.diagonal,conjTranspose_sum,Finset.sum_mul,Finset.mul_sum,h]

end SharpPeriods.SchmidMatrix
