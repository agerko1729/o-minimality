module

public import PeriodHodge.Barrier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Interior estimate on a disc

Nonnegative smooth energy satisfying `h² ≤ K Δh` decays
inversely with the square of the distance to the boundary.
The estimate does not require division by the energy at its zeros.
-/

noncomputable section

open Set Metric Complex
open scoped Topology

namespace SharpPeriods.Hodge

variable {f : ℂ → ℝ} {c z : ℂ} {R K : ℝ}

private theorem peak_bound (hf : Smooth f z) (hp : 0 < f z) (hk : 0 ≤ K)
    (he : (f z)^2 ≤ K * lap f z) (hg : 0 < barrier c R z)
    (hm : IsLocalMax (fun x => barrier c R x * barrier c R x * f x) z) :
    (barrier c R z)^2 * f z ≤ 24 * K * R^2 := by
  let g := barrier c R
  have h := weighted_peak hf (barrier_smooth c z R) hg hm
  have h1 := h 1
  have hi := h I
  rw [dd_barrier, d_barrier] at h1 hi
  simp only [one_re, one_im, I_re, I_im] at h1 hi
  have e : (z.re - c.re)^2 + (z.im - c.im)^2 = R^2 - g z := by
    rw [show g z = R^2 - ‖z - c‖^2 from rfl, Complex.sq_norm, Complex.normSq_apply, sub_re, sub_im]
    ring
  have hlarge : (g z)^2 * lap f z ≤ 24 * R^2 * f z := by
    have h' := congrArg (fun x : ℝ => 24 * x * f z) e
    dsimp only [lap, g] at h' ⊢
    linarith only [h1, hi, h', mul_nonneg hg.le hp.le]
  apply le_of_mul_le_mul_right _ hp
  calc
    _ = (g z)^2 * (f z)^2 := by dsimp [g]; ring
    _ ≤ (g z)^2 * (K * lap f z) := mul_le_mul_of_nonneg_left he (sq_nonneg _)
    _ = K * ((g z)^2 * lap f z) := by ring
    _ ≤ K * (24 * R^2 * f z) := mul_le_mul_of_nonneg_left hlarge hk
    _ = _ := by ring

theorem schwarz (hr : 0 < R) (hk : 0 ≤ K)
    (hf : ∀ z ∈ closedBall c R, Smooth f z)
    (he : ∀ z ∈ ball c R, (f z)^2 ≤ K * lap f z) :
    R^2 * f c ≤ 24 * K := by
  by_cases hp : 0 < f c
  swap
  · exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (le_of_not_gt hp)).trans (by positivity)
  let g := barrier c R
  let F := fun x => g x * g x * f x
  have hc : c ∈ closedBall c R := mem_closedBall_self hr.le
  have hF : ContinuousOn F (closedBall c R) := by
    intro z hz
    have h := barrier_smooth c z R
    exact ((h.mul h).mul (hf z hz)).continuousAt.continuousWithinAt
  obtain ⟨z, hz, hm⟩ := (isCompact_closedBall c R).exists_isMaxOn ⟨c, hc⟩ hF
  have e : F c = R^2 * R^2 * f c := by simp [F, g, barrier]
  have hh : R^2 * R^2 * f c ≤ F z := e ▸ hm hc
  have hpos : 0 < g z * g z * f z := lt_of_lt_of_le (by positivity) hh
  have hfp : 0 < f z := pos_of_mul_pos_right hpos (mul_self_nonneg _)
  have hzn : ‖z - c‖ ≤ R := by simpa [mem_closedBall, dist_eq_norm] using hz
  have hgp : 0 < g z := by
    have hge : 0 ≤ g z := by dsimp [g, barrier]; nlinarith [norm_nonneg (z - c)]
    apply lt_of_le_of_ne hge
    intro h0
    simp [← h0] at hpos
  have hb : z ∈ ball c R := by
    rw [mem_ball, dist_eq_norm]
    apply lt_of_le_of_ne hzn
    intro e
    simp [g, barrier, e] at hgp
  have hl := hm.isLocalMax (Filter.mem_of_superset (isOpen_ball.mem_nhds hb) ball_subset_closedBall)
  have h := peak_bound (hf _ hz) hfp hk (he _ hb) hgp hl
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hr)
  dsimp [F, g] at hh
  linarith only [hh, h]

end SharpPeriods.Hodge
