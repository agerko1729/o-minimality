module

public import PeriodSchmidNorm.Sum
public import PeriodSchmidNorm.Cylinder

@[expose] public section

/-! # Uniform polynomial length bounds on the full unit strip. -/

noncomputable section

open Set Filter Matrix Complex SharpPeriods.Exponential
open scoped Matrix.Norms.Operator ComplexOrder Topology ContDiff
namespace SharpPeriods.SchmidNorm
open Hodge
variable {r : ℕ}

variable (F : Grading upper r) (N : Mat r) {z : ℂ} (hz : z∈upper)
variable (v : Vec r) (k : ℕ)

theorem uniform (per : Periodic F N) (hv : chain N v (k+1)=0) (e : v≠0) :
    ∃x∈rect 1,IsMaxOn (total F N v k) band x := by
  let t := total F N v k
  have hp : ∀z∈upper,0<t z := fun _ hz => total_pos F N hz v k e
  have ht : regular t := fun _ hz => (jet F N hz v k).1
  have a : regular (log t) := fun z hz => (ht z hz).log (hp z hz).ne'
  have b : shiftOne (log t) := fun z hz => congrArg Real.log (periodic F N hz v k per)
  have c (z) (hz : z∈upper) : z.im * D I (log t) z≤K F + k := by
    rw [d_log I (ht z hz).diff (hp z hz).ne',mul_left_comm,inv_mul_le_iff₀ (hp z hz),mul_comm (t z)]
    exact total_y F N hz v k
  have d (z) (hz : z∈upper) : 0 ≤ lap (log t) z := by
    rw [lap_log (ht z hz) (hp z hz)]
    exact div_nonneg (sub_nonneg.mpr (inequality F N hz v k e hv)) (sq_nonneg _)
  obtain ⟨x,hx,g⟩ := cylinder a b _ c d
  exact ⟨x,hx,fun z hz => (Real.log_le_log_iff (hp z (target hz)) (hp x (target (strip hx)))).mp (g hz)⟩

include hz in
theorem entry (j : ℕ) (hj : j ≤ k) :
    w k j z * F.lengthSq (u N v j z) z ≤ total F N v k z := by
  rw [norm,length]
  exact Finset.single_le_sum (s:=Finset.range (k+1)) (a:=j)
    (f:=fun i => w k i z * P (F.H z) (u N v i z) (u N v i z)) (fun i hi => mul_nonneg (w_pos k i hz (by simpa using hi)).le
    (nonneg _ _ (F.pos z hz))) (Finset.mem_range.mpr (by omega))

theorem transported (per : Periodic F N) (hv : chain N v (k+1)=0) (j : ℕ) :
    ∃C : ℝ,0≤C ∧ ∀z∈band,F.lengthSq (u N v j z) z ≤ C * z.im ^ ((k:ℤ)-2*(j:ℤ)) := by
  by_cases hs : v = 0 ∨ k < j
  · have t : chain N v j = 0 := hs.elim (fun h => by rw [chain,h,mulVec_zero]) (killed N v j hv)
    refine ⟨0,le_rfl,fun z _ => ?_⟩
    rw [u,t,mulVec_zero,length,zero₁,zero_mul]
  have e : v≠0 := fun e => hs (Or.inl e)
  have hj : j≤k := le_of_not_gt fun h => hs (Or.inr h)
  obtain ⟨x,hx,b⟩ := uniform F N v k per hv e
  have h := factor_pos k j hj
  let C := total F N v k x / factor k j
  refine ⟨C,(div_pos (total_pos _ _ (target (strip hx)) _ _ e) h).le,fun z hz => ?_⟩
  have g := (entry F N (target hz) v k j hj).trans (b hz)
  have p : 0<z.im := target hz
  rw [show (k:ℤ)-2*(j:ℤ)= -degree k j by unfold degree;omega,
    _root_.zpow_neg,←div_eq_mul_inv,le_div_iff₀ (zpow_pos p _)]
  apply (le_div_iff₀ h).mpr
  rw [w] at g
  linarith only [g]
end SharpPeriods.SchmidNorm
