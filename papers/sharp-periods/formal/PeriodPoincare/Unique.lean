module

public import PeriodPoincare.Euler
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp

@[expose] public section

/-!
# Uniqueness for the Euler equation
-/

noncomputable section

open Set Filter Metric
open scoped Classical Topology BigOperators

namespace SharpPeriods.Poincare

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup H] [NormedSpace ℂ H]

variable {x : E} {f : E → H}

theorem radial_derivative (k : ℕ) (v : E) (a : ℂ) (h : DifferentiableAt ℂ f (x + a • v)) :
    HasDerivAt (fun t : ℂ => t^(k+1) • f (x+t • v))
      (a^k • euler x (k+1) f (x+a • v)) a := by
  have line : HasDerivAt (fun t : ℂ => x+t • v) v a := by
    simpa using (((hasDerivAt_id' a).smul_const v).const_add x)
  have g := (hasDerivAt_pow (k+1) a).smul (h.hasFDerivAt.comp_hasDerivAt _ line)
  convert g using 1 <;> try rfl
  rw [euler, add_sub_cancel_left, map_smul, smul_add, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    smul_smul, pow_succ, Nat.add_sub_cancel]
  rw [mul_comm (a^k) (↑(k+1) : ℂ)]
  rfl

/-- A solution of the homogeneous Euler equation with positive
weight is zero near the center. -/
theorem euler_unique (k : ℕ) (hd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ f y)
    (he : euler x (k+1) f =ᶠ[𝓝 x] 0) : f =ᶠ[𝓝 x] 0 := by
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp (hd.and he)
  filter_upwards [ball_mem_nhds x (half_pos hr)] with y hy
  let g := fun t : ℂ => t^(k+1) • f (x+t • (y-x))
  have a (t : ℂ) (ht : t ∈ ball 0 2) : HasDerivAt g 0 t := by
    have w : x+t • (y-x) ∈ ball x r := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
      rw [mem_ball, dist_zero_right] at ht
      rw [mem_ball, dist_eq_norm] at hy
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right ht.le (norm_nonneg _)) (by linarith)
    have p := radial_derivative k (y-x) t (h w).1
    rw [(h w).2, Pi.zero_apply, smul_zero] at p
    exact p
  have p : g 1 = g 0 :=
    isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected
      (fun t ht => (a t ht).differentiableAt.differentiableWithinAt) (fun t ht => (a t ht).deriv)
      (by simp) (by simp)
  simpa [g, pow_succ] using p

end SharpPeriods.Poincare
