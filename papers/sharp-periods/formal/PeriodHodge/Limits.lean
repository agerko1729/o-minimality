module

public import Mathlib.Analysis.ODE.Gronwall

@[expose] public section

/-!
# A limit of transport operators

On a fixed interval, solutions of a linear equation with common initial
value converge at the endpoint if the coefficients converge uniformly.
We use this for loops shrinking to a regular singularity.
-/

open Set Filter
open scoped Topology

namespace SharpPeriods.Disc

variable {V : Type*} [NormedRing V] [NormedAlgebra ℝ V] {ι : Type*} {l : Filter ι}

/-- The coefficient of the limiting transport is constant. -/
theorem transport_limit {P Y : ι → ℝ → V} {B : V} {X : ℝ → V}
    (hX : ∀ t, HasDerivAt X (B * X t) t)
    (hY : ∀ᶠ i in l, Y i 0 = X 0 ∧ ∀ t, HasDerivAt (Y i) (P i t * Y i t) t)
    (hP : ∀ ε > 0, ∀ᶠ i in l, ∀ t, ‖P i t - B‖ ≤ ε) :
    Tendsto (fun i => Y i 1) l (𝓝 (X 1)) := by
  have hc : Continuous X := continuous_iff_continuousAt.mpr fun t => (hX t).continuousAt
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image (K := Icc (0 : ℝ) 1) hc.norm.continuousOn
  have hb (t) (ht : t ∈ Icc (0 : ℝ) 1) : ‖X t‖ ≤ C := hC ⟨t, ht, rfl⟩
  have hpos : 0 < C + 1 := by linarith [hb 0 ⟨le_rfl, zero_le_one⟩, norm_nonneg (X 0)]
  let K := ‖B‖ + 1
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ, hd, he⟩ := Metric.continuousAt_iff.mp
    ((gronwallBound_continuous_ε 0 K 1).continuousAt (x := 0)) ε hε
  let η := δ / 2
  have hη : 0 < η := half_pos hd
  have hsmall : gronwallBound 0 K η 1 < ε := by
    have h := he (show dist η 0 < δ by rw [Real.dist_eq, sub_zero, abs_of_pos hη]; exact half_lt_self hd)
    rw [gronwallBound_ε0_δ0, Real.dist_eq, sub_zero] at h
    exact (le_abs_self _).trans_lt h
  filter_upwards [hY, hP 1 zero_lt_one, hP (η / (C+1)) (div_pos hη hpos)] with i hi h1 h2
  let f := fun t => Y i t - X t
  let d := fun t => P i t * Y i t - B * X t
  have hf (t) : HasDerivAt f (d t) t := (hi.2 t).sub (hX t)
  have hg (t) (ht : t ∈ Ico (0 : ℝ) 1) : ‖d t‖ ≤ K * ‖f t‖ + η := by
    have hk : ‖P i t‖ ≤ K := by dsimp [K]; linarith [norm_sub_norm_le (P i t) B, h1 t]
    have hx : ‖X t‖ ≤ C+1 := (hb t ⟨ht.1, ht.2.le⟩).trans (le_add_of_nonneg_right zero_le_one)
    calc
      ‖d t‖ = ‖P i t * f t + (P i t - B) * X t‖ := by simp [f, d, mul_sub, sub_mul]
      _ ≤ ‖P i t * f t‖ + ‖(P i t - B) * X t‖ := norm_add_le _ _
      _ ≤ K * ‖f t‖ + η := add_le_add
        ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hk (norm_nonneg _)))
        ((norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left hx (norm_nonneg _)).trans
          ((le_div_iff₀ hpos).mp (h2 t))))
  have h := norm_le_gronwallBound_of_norm_deriv_right_le
    (fun t _ => (hf t).continuousAt.continuousWithinAt)
    (fun t _ => (hf t).hasDerivWithinAt)
    (show ‖f 0‖ ≤ 0 by simp [f, hi.1]) hg 1 ⟨zero_le_one, le_rfl⟩
  rw [sub_zero] at h
  rw [dist_eq_norm]
  exact h.trans_lt hsmall

end SharpPeriods.Disc
