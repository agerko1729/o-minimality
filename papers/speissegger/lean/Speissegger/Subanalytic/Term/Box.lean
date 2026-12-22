module

public import Hilbert16.Interior.KnownAnalytic
public import Hilbert16.Interior.Decisions

/-! # Encoded graphs of analytic functions restricted to a cube -/

@[expose] public section
noncomputable section
open Set Metric Hilbert16.Projection
namespace Speissegger.Subanalytic.Terms

variable {I ι : Type} [Fintype ι] {a : ι → ℝ} {r R : ℝ} {F : (ι → ℝ) → ℝ}

lemma interior_known (hr : 0 < R) (ha : AnalyticOnNhd ℝ F (closedBall a R)) :
    Known (fun _ : I => ball a R) (fun _ => F) := by
  let q := fun i (z : ι → ℝ) => R^2 - (z i - a i)^2
  have hq (i z) : AnalyticAt ℝ (q i) z := by
    have h := (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).analyticAt z
    exact analyticAt_const.sub ((h.sub analyticAt_const).pow 2)
  refine Known.boundedGraph q hq ?_ (isCompact_closedBall _ _) ball_subset_closedBall F ha
  intro x
  rw [mem_ball,dist_pi_lt_iff hr]
  refine forall_congr' fun i => ?_
  simp only [q,sub_pos,sq_lt_sq,abs_of_pos hr,Real.dist_eq]

lemma cube_decision (hr : 0 ≤ r) :
    Decision (fun _ : I => univ) (fun _ z => z ∈ closedBall a r) := by
  let s : I → Set (ι → ℝ) := fun _ => univ
  have hs : Encoded s := .univ
  have hi (i : ι) : Decision s (fun _ z => |z i - a i| ≤ r) := by
    have h := (Known.ident hs).clm (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)
    exact (h.sub (Known.const hs (a i))).abs.le (Known.const hs r)
  refine (Decision.all hs hi).congr fun _ z _ => ?_
  rw [mem_closedBall,dist_pi_le_iff hr]
  simp only [Real.dist_eq]

lemma box_known (hr : 0 < r) (hR : r < R) (ha : AnalyticOnNhd ℝ F (closedBall a R)) :
    Known (fun _ : I => univ) (fun _ => (closedBall a r).indicator F) := by
  classical
  have hd := cube_decision (I := I) (a := a) hr.le
  have h := (interior_known (I := I) (hr.trans hR) ha).restrict hd.yes
    (fun _ _ h => closedBall_subset_ball hR h.2)
  have h' := Known.const hd.no (0:ℝ)
  unfold Known
  convert Encoded.union h h' using 1
  ext i z
  by_cases hh : z.1 ∈ closedBall a r <;> simp [whereAt,hh,-mem_closedBall]

end Speissegger.Subanalytic.Terms
