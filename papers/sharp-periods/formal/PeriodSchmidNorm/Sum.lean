module

public import PeriodSchmidNorm.Energy
public import PeriodSchmidNorm.Square
public import PeriodSchmidNorm.Chain

@[expose] public section

/-! # Subharmonicity inequality and vertical slope of the weighted sum of transported lengths. -/

noncomputable section

open Set Filter Matrix Complex SharpPeriods.Exponential
open scoped Matrix.Norms.Operator ComplexOrder Topology ContDiff
namespace SharpPeriods.SchmidNorm
open Hodge
variable {r : ℕ}

variable (F : Grading upper r) (N : Mat r) {z : ℂ} (hz : z∈upper)
variable (v : Vec r) (k : ℕ)

abbrev row (z : ℂ) : Seq r := fun i => u N v i z
def X (z : ℂ) := act (A F z) (row N v z) - next (row N v z) - prev k z (row N v z)
def Y (z : ℂ) := act (B F z) (row N v z) + diag k z (row N v z)
def term (i : ℕ) (z : ℂ) := w k i z * m F N v i z
def total (z : ℂ) := ∑i∈Finset.range (k+1),term F N v k i z

theorem norm : total F N v k z = Q k z (F.H z) (row N v z) (row N v z) := by
  simp only [total,term,m,pair_at,Q,row]

theorem last (hv : chain N v (k+1) = 0) {j : ℕ} (h : k < j) : row N v z j = 0 := by
  rw [row,u,killed N v j hv h,mulVec_zero]

include hz

theorem periodic (h : Periodic F N) : total F N v k (z+1) = total F N v k z := by
  simp only [total,term,w,m,period F N hz h,add_im,one_im,add_zero]

theorem total_pos (h : v≠0) : 0<total F N v k z := by
  rw [norm]
  apply pd _ _ _ _ (F.pos z hz) hz
  simpa only [row,u,chain,pow_zero,one_mulVec] using faithful N z h

theorem jet : Smooth (total F N v k) z ∧
    (∀t,D t (total F N v k) z = ∑i∈Finset.range (k+1),D t (term F N v k i) z) ∧
    lap (total F N v k) z = ∑i∈Finset.range (k+1),lap (term F N v k i) z :=
  sum_calc _ _ (fun i _ => (w_smooth k i hz).mul (m_smooth F N hz v i))

theorem term_y (i : ℕ) : D I (term F N v k i) z =
    w k i z * P (F.H z) (row N v z i) (Y F N v k z i) := by
  unfold term
  rw [d_mul I (w_smooth k i hz).diff (m_smooth F N hz v i).diff,w_y _ _ hz,m_y F N hz,m,pair_at]
  simp only [Y,Pi.add_apply,act,diag,row,add₂,scale₂]
  ring

theorem first_y : D I (total F N v k) z = Q k z (F.H z) (row N v z) (Y F N v k z) := by
  rw [(jet F N hz v k).2.1]
  exact Finset.sum_congr rfl fun i _ => term_y F N hz v k i

theorem first_x (h : chain N v (k+1)=0) :
    D 1 (total F N v k) z = Q k z (F.H z) (row N v z) (X F N v k z) := by
  rw [X,q_sub₂,q_sub₂,equal_cross _ _ _ _ (F.pos z hz) hz (last N v k h (by omega)),
      (jet F N hz v k).2.1,Q,Q,←Finset.sum_sub_distrib,←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold term
  rw [d_mul 1 (w_smooth k i hz).diff (m_smooth F N hz v i).diff,w_x _ _ hz,m_x F N hz]
  simp only [act,row,next]
  ring


theorem total_y : z.im * D I (total F N v k) z ≤ (K F + k) * total F N v k z := by
  rw [first_y _ _ hz,norm,Q,Q,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have t : i ≤ k := by simpa using hi
  let x := row N v z i
  have h := slope F hz x
  have d : z.im * a k i z ≤ k := by
    rw [a,mul_div_cancel₀ _ (ne_of_gt hz),degree_real]
    have := (Nat.cast_le (α:=ℝ)).mpr t
    linarith
  rw [mul_left_comm z.im,mul_left_comm (K F + k)]
  apply mul_le_mul_of_nonneg_left _ (w_pos k i hz t).le
  change z.im * P (F.H z) x (B F z *ᵥ x + a k i z • x) ≤ (K F + k) * P (F.H z) x x
  rw [add₂,scale₂,mul_add,add_mul,←mul_assoc]
  exact add_le_add h (mul_le_mul_of_nonneg_right d (nonneg _ x (F.pos z hz)))

theorem second (h : chain N v (k+1)=0) :
    lap (total F N v k) z = Q k z (F.H z) (X F N v k z) (X F N v k z) +
      Q k z (F.H z) (Y F N v k z) (Y F N v k z) := by
  have t := square k z (F.H z) (row N v z) (F.pos z hz) hz (last N v k h (by omega))
    (adjA F hz) (last N v k h (by omega))
  rw [(jet F N hz v k).2.2,X,t]
  simp only [Q,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold term
  rw [lap_mul (w_smooth k i hz) (m_smooth F N hz v i),w_lap k i hz,w_x k i hz,w_y k i hz,
    m_lap F N hz,m_y F N hz,m,pair_at]
  simp only [Y,act,diag,row,next,Pi.add_apply,add₁,add₂,scale₁,scale₂,
      symmetric _ (B F z *ᵥ u N v i z) (u N v i z) (F.pos z hz).isHermitian]
  ring

theorem inequality (e : v≠0) (h : chain N v (k+1)=0) :
    (D 1 (total F N v k) z)^2 + (D I (total F N v k) z)^2 ≤
      total F N v k z * lap (total F N v k) z := by
  have pos := total_pos F N hz v k e
  rw [norm] at pos
  rw [first_x F N hz v k h,first_y F N hz,norm,second F N hz v k h,mul_add]
  exact add_le_add (cs k z _ _ _ (F.pos z hz) hz pos) (cs k z _ _ _ (F.pos z hz) hz pos)

end SharpPeriods.SchmidNorm
