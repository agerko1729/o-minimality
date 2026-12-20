module

public import PeriodRelativeBettiSubmersion.Graph
public import PeriodHypercover.Lifts

@[expose] public section

/-!
# A convergent lifting property produces compact local refinements
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent

open scoped BigOperators

open Set Filter SharpLN.LN
open scoped Topology
open Stokes.Description (Described)
open Hypercover (Lifts)

variable {n : ℕ}

theorem smallBall (a : RealSpace n) {r : ℝ} (hr : 0 < r) : Described (· ∈ Metric.ball a r) := by
  have h (i : Fin n) := (Stokes.Description.Poly.var i).sub (Stokes.Description.Poly.const (a i))
  refine (Described.all fun i =>
    (((h i).le (Stokes.Description.Poly.const (-r))).neg).both
    ((Stokes.Description.Poly.const r).le (h i)).neg).of_iff fun x => ?_
  simp only [not_le,Metric.mem_ball,dist_pi_lt_iff hr,Real.dist_eq,abs_lt]

theorem capTame {r : ℝ} (hr : 0 ≤ r) : Described (fun x : RealSpace n => ‖x‖ ≤ r) := by
  let h := fun i : Fin n => Stokes.Description.Poly.var i
  refine (Described.all fun i => ((Stokes.Description.Poly.const (-r)).le (h i)).both
    ((h i).le (Stokes.Description.Poly.const r))).of_iff fun x => ?_
  simp only [pi_norm_le_iff_of_nonneg hr,Real.norm_eq_abs,abs_le]

/-- Compact lifting imposes a single bound near each point,
even when the fibers themselves are unbounded. -/
theorem boundedLifts {X Y : Type} [TopologicalSpace X] [MetricSpace Y] {p : X → Y}
    (h : Lifts p) (s : C(X,ℝ)) (b : Y) :
    ∃ r > (0 : ℝ), ∀ᶠ y in 𝓝 b, ∃ x, p x = y ∧ s x ≤ r := by
  by_contra hn
  have hy (i : ℕ) : ∃ y ∈ Metric.ball b (1/((i:ℝ)+1)), ∀ x, p x = y → (i:ℝ)+1 < s x := by
    by_contra! he
    exact hn ⟨(i:ℝ)+1,by positivity,Filter.mem_of_superset (Metric.ball_mem_nhds _ (by positivity)) he⟩
  choose y hy hh using hy
  have ht : Tendsto y atTop (𝓝 b) := tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) (fun j => (hy j).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  obtain ⟨φ,z,a,hφ,hz,_,he⟩ := h y b ht
  obtain ⟨i,hi,hv⟩ := (((tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop).eventually
    (eventually_gt_atTop (s a))).and (((s.continuous.tendsto a).comp hz).eventually
      (eventually_lt_nhds (lt_add_one (s a))))).exists
  have h := hh (φ i) (z i) (he i)
  change s a < (φ i : ℝ) at hi
  change s (z i) < s a + 1 at hv
  linarith

end SharpPeriods.Hyperdescent
