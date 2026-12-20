module

public import PeriodRelativeBettiMotion.StepCount
public import PeriodRelativeBettiMotion.Confinement

@[expose] public section

/-!
# Continuity of the elementary isotopy through a drop in cardinality
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Motion

open Set Filter unitInterval
open scoped Topology Classical

def side (q : Bool) (e : ℂ ≃ ℂ) := if q then e else e.symm

private theorem sides (q : Bool) {ε : ℝ} (e : ℂ ≃ ℂ) (hb : ∀ z, dist z (e z) < ε) (z : ℂ) :
    dist (side q e z) z < ε := by
  cases q with
  | false =>
    change dist (e.symm z) z < _
    simpa only [Equiv.apply_symm_apply] using hb (e.symm z)
  | true => exact (dist_comm _ _).trans_lt (hb z)

variable {B : Type} [MetricSpace B] (A : B × I → Config) (k : ℕ) (h : Tracks A) (hc : ConstantCount A)

def Still := ∀ b, count A b < k → ∀ t, A (b,t) = A (b,0)

include hc in
theorem continuous_move (hs : Still A k) (q : Bool) :
    Continuous (fun p : (B × I) × ℂ => side q (move A k h p.1) p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨⟨b,t⟩,z⟩
  have ht : ContinuousAt (fun p : (B × I) × ℂ => p.1.1) ((b,t),z) := (continuous_fst.comp continuous_fst).continuousAt
  by_cases hz : 0 < tick A k b
  · obtain ⟨n,hn⟩ := bounded_steps A k h hz
    have hd : Continuous (fun p : (B × I) × ℂ => side q ((finiteMove A k h n).e p.1) p.2) := by
      cases q
      · exact (finiteMove A k h n).reverse
      · exact (finiteMove A k h n).forward
    refine hd.continuousAt.congr_of_eventuallyEq ?_
    filter_upwards [ht.eventually hn] with p hp
    exact congrArg (fun e => side q e p.2) (hp p.1.2)
  have hr : ¬ 0 < radius A k b := mt (tick_pos A k h b).mpr hz
  have hk : count A b < k := lt_of_not_ge (mt (radius_pos A k h hc b).mpr hr)
  have hr₀ := (le_of_not_gt hr).antisymm (radius_nonneg A k b)
  have he : side q (move A k h (b,t)) z = z := by rw [move_off A k h hz];cases q <;> rfl
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have h₁ := ht.eventually (approaches A k h hr₀ (hs b hk) (half_pos hε))
  have h₂ : ∀ᶠ p : (B × I) × ℂ in 𝓝 ((b,t),z), dist p.2 z < ε/2 :=
    (continuous_snd.continuousAt (x := ((b,t),z))).eventually (show ∀ᶠ w in 𝓝 z, dist w z < ε/2 from
      Metric.ball_mem_nhds z (half_pos hε))
  filter_upwards [h₁,h₂] with p hp hd
  rw [he]
  have hm := sides q (move A k h p.1) (hp _ _) p.2
  linarith [dist_triangle (side q (move A k h p.1) p.2) p.2 z]

/-- Correct the motion of configurations of size k, acting by
the identity where the cardinality is smaller. -/
def level (hs : Still A k) : Action (B × I) ℂ :=
  ⟨move A k h,continuous_move A k h hc hs true,continuous_move A k h hc hs false⟩

theorem level_match (hs : Still A k) {b : B} (hk : count A b ≤ k) (t : I) :
    (A (b,0)).image ((level A k h hc hs).e (b,t)) = A (b,t) := by
  change (A (b,0)).image (move A k h (b,t)) = _
  rcases hk.eq_or_lt with he | he
  · exact moves_set A k h hc he t
  have ht : ¬ 0 < tick A k b := fun hz =>
    he.not_ge ((radius_pos A k h hc b).mp ((tick_pos A k h b).mp hz))
  rw [move_off A k h ht,hs b he t]
  simp

end SharpPeriods.RelativeBetti.Motion
