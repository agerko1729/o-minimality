module

public import PeriodHodge.Schwarz
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Decay and the multiplier of translation

Compare the logarithm of the squared length of a flat vector at the
endpoints of a unit horizontal segment high in the upper half-plane.
-/

noncomputable section

open Set Metric Complex
open scoped Topology

namespace SharpPeriods.Hodge

def upper : Set ℂ := {z | 0 < z.im}

theorem open_upper : IsOpen upper := isOpen_lt continuous_const continuous_im

theorem connected_upper : IsPreconnected upper :=
  (convex_halfSpace_gt imCLM.toLinearMap.isLinear 0).isPreconnected

private theorem disc_upper {z : ℂ} {R : ℝ} (hz : R < z.im) : closedBall z R ⊆ upper := by
  intro w hw
  rw [mem_closedBall, dist_eq_norm] at hw
  have h := neg_le_of_abs_le ((abs_im_le_norm (w - z)).trans hw)
  rw [sub_im] at h
  change 0 < w.im
  linarith

/-- A positive scalar with a constant multiplier on translation and
logarithmic derivative controlled by the energy has multiplier one. -/
theorem multiplier {m f : ℂ → ℝ} {A K : ℝ} (hk : 0 ≤ K)
    (hf : ∀ z ∈ upper, Smooth f z) (he : ∀ z ∈ upper, (f z)^2 ≤ K * lap f z)
    (hm : ∀ z ∈ upper, DifferentiableAt ℝ m z) (hp : ∀ z ∈ upper, 0 < m z)
    (hd : ∀ z ∈ upper, (D 1 m z)^2 ≤ 4 * f z * (m z)^2)
    (ha : ∀ z ∈ upper, m (z+1) = A * m z) : A = 1 := by
  have hi : I ∈ upper := by simp [upper]
  have hA : 0 < A := by
    have h := hp (I+1) (by simp [upper])
    rw [ha I hi] at h
    exact pos_of_mul_pos_left h (hp I hi).le
  have hbound (R : ℝ) (hr : 0 < R) : R^2 * (Real.log A)^2 ≤ 96 * K := by
    let z := (R+1) • I
    let L := fun x : ℝ => z + x • (1 : ℂ)
    have hy (t) : R < (L t).im := by simp [L, z]
    have hs (t) : L t ∈ upper := hr.trans (hy t)
    let g := fun t => Real.log (m (L t))
    let d := fun t => D 1 m (L t) / m (L t)
    have hg (t) : HasDerivAt g (d t) t :=
      (line_deriv z 1 (hm _ (hs t))).log (hp _ (hs t)).ne'
    obtain ⟨t, _, ht⟩ := exists_hasDerivAt_eq_slope g d zero_lt_one
      (fun x _ => (hg x).continuousAt.continuousWithinAt) (fun x _ => hg x)
    have e : L 1 = L 0 + 1 := by simp [L]
    dsimp only [g] at ht
    rw [e, ha _ (hs 0), Real.log_mul hA.ne' (hp _ (hs 0)).ne', sub_zero, div_one,
      add_sub_cancel_right] at ht
    have hl : (Real.log A)^2 ≤ 4 * f (L t) := by
      rw [← ht, show d t = D 1 m (L t) / m (L t) from rfl, div_pow,
        div_le_iff₀ (sq_pos_of_pos (hp _ (hs t)))]
      exact hd _ (hs t)
    have hb := disc_upper (hy t)
    have h := schwarz hr hk (fun _ hz => hf _ (hb hz))
      (fun _ hz => he _ (hb (ball_subset_closedBall hz)))
    linarith only [h, mul_le_mul_of_nonneg_left hl (sq_nonneg R)]
  have hlog : Real.log A = 0 := by
    by_contra hn
    have hh : 0 < (Real.log A)^2 := sq_pos_of_ne_zero hn
    let s := (96*K + 1)/(Real.log A)^2
    have hs : 0 < s := div_pos (by linarith) hh
    have h := hbound _ (Real.sqrt_pos.mpr hs)
    rw [Real.sq_sqrt hs.le, show s = _ / _ from rfl, div_mul_cancel₀ _ hh.ne'] at h
    linarith
  exact Real.log_injOn_pos hA zero_lt_one (hlog.trans Real.log_one.symm)

end SharpPeriods.Hodge
