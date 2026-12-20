module

public import PeriodSchmidMatrix.Limits

@[expose] public section

/-! # Preservation of determinant and positivity in the graded limit. -/

noncomputable section

open Set Filter Matrix Complex SharpPeriods.Exponential
open scoped Matrix.Norms.Operator ComplexOrder Topology ContDiff
namespace SharpPeriods.SchmidMatrix
open Hodge SchmidScale SchmidSplit
variable {r n : ℕ}

variable (d : Fin r → ℤ) (Q : Mat r)

theorem det_dilation {t : ℝ} (ht : t≠0) (deg : ∑i,d i=0) :
    (dilation d t).det = 1 := by
  have prod (s : Finset (Fin r)) : ∏i∈s, ((t^d i:ℝ):ℂ) = ↑(t^(∑i∈s,d i)) := by
    induction s using Finset.induction with
    | empty => simp
    | @insert a s h ih => rw [Finset.prod_insert h,Finset.sum_insert h,ih,zpow_add₀ ht,ofReal_mul]
  rw [dilation,det_diagonal,prod,deg,zpow_zero,ofReal_one]

theorem det_change {t : ℝ} (ht : t≠0) (deg : ∑i,d i=0) :
    (changeForm d Q t).det = Q.det := by
  rw [changeForm,det_mul,det_mul,det_dilation d (inv_ne_zero ht) deg,one_mul,mul_one]

variable {l : Filter ℝ} [l.NeBot] (hl : l≤atTop) (deg : ∑i,d i=0)
include hl deg in
theorem det_limit {R : Mat r} (h : Tendsto (changeForm d Q) l (𝓝 R)) :
    R.det = Q.det := by
  have hd : Continuous (fun R : Mat r => R.det) := continuous_id.matrix_det
  refine tendsto_nhds_unique_of_eventuallyEq ((hd.tendsto R).comp h) tendsto_const_nhds ?_
  filter_upwards [hl (eventually_gt_atTop (0:ℝ))] with t ht
  exact det_change d Q ht.ne' deg

include hl deg in
theorem recover {R B : Mat r} {E : ℝ → Mat r}
    (h : Tendsto (changeForm d Q) l (𝓝 R))
    (hB : Tendsto (fun t => changeForm d (Q*E t) t) l (𝓝 B))
    (u : Q.det≠0) :
    Tendsto (fun t => changeOp d (E t) t) l (𝓝 (R.det⁻¹ • (R.adjugate * B))) := by
  have ha : Continuous (fun R : Mat r => R.adjugate) := continuous_id.matrix_adjugate
  refine ((((ha.tendsto R).comp h).mul hB).const_smul R.det⁻¹).congr' ?_
  filter_upwards [hl (eventually_gt_atTop (0:ℝ))] with t ht
  rw [Function.comp_apply,← change_product _ _ _ _ ht.ne',←mul_assoc,adjugate_mul,
    det_change _ _ ht.ne' deg,det_limit _ _ hl deg h,smul_mul_assoc,one_mul,
    smul_smul,inv_mul_cancel₀ u,one_smul]

omit [l.NeBot] in
theorem star_limit {G : ℝ → Mat r} {H : Mat r} (h : Tendsto G l (𝓝 H)) :
    Tendsto (fun t => (G t)ᴴ) l (𝓝 Hᴴ) := by
  have hc : Continuous (fun A : Mat r => Aᴴ) := continuous_id.matrix_conjTranspose
  exact (hc.tendsto H).comp h

theorem positive_limit {G : ℝ → Mat r} {H : Mat r} (h : Tendsto G l (𝓝 H))
    (p : ∀ᶠt in l, (G t).PosSemidef) (u : IsUnit H) : H.PosDef := by
  have hp : H.PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
    · exact tendsto_nhds_unique_of_eventuallyEq (star_limit h) h (p.mono fun _ hp => hp.1)
    · have hc : Continuous (fun A : Mat r => star x ⬝ᵥ A *ᵥ x) :=
        continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)
      exact ge_of_tendsto ((hc.tendsto H).comp h) (p.mono fun _ h => h.dotProduct_mulVec_nonneg x)
  exact hp.posDef_iff_isUnit.mpr u

end SharpPeriods.SchmidMatrix
