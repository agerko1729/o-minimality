module

public import PeriodHodge.Peak
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A quadratic barrier for the Laplacian
-/

noncomputable section

open Complex Filter
open scoped Topology

namespace SharpPeriods.Hodge

variable {f g : ℂ → ℝ} {z : ℂ}

private theorem near (hf : Smooth f z) : ∀ᶠ x in 𝓝 z, DifferentiableAt ℝ f x :=
  ((hf.of_le (m := 1) (by simp)).eventually (by simp)).mono (fun _ h => h.differentiableAt one_ne_zero)

private theorem dd_mul (hf : Smooth f z) (hg : Smooth g z) (v : ℂ) :
    D v (D v (fun w => f w * g w)) z =
      f z * D v (D v g) z + 2 * D v f z * D v g z + D v (D v f) z * g z := by
  have e : D v (fun w => f w * g w) =ᶠ[𝓝 z] fun w => f w * D v g w + D v f w * g w := by
    filter_upwards [near hf, near hg] with x h1 h2 using d_mul v h1 h2
  have h1 : Smooth (fun w => f w * D v g w) z := hf.mul (hg.d v)
  have h2 : Smooth (fun w => D v f w * g w) z := (hf.d v).mul hg
  rw [d_congr _ e, d_add _ h1.diff h2.diff, d_mul _ hf.diff (hg.d v).diff,
    d_mul _ (hf.d v).diff hg.diff]
  ring

/-- At an interior maximum of the weighted energy one can eliminate
the first derivative of the energy without dividing by it. -/
theorem weighted_peak (hf : Smooth f z) (hg : Smooth g z) (hz : 0 < g z)
    (hm : IsLocalMax (fun w => g w * g w * f w) z) (v : ℂ) :
    (g z)^2 * D v (D v f) z ≤ (6 * (D v g z)^2 - 2 * g z * D v (D v g) z) * f z := by
  have hs : Smooth (fun w => g w * g w) z := hg.mul hg
  have h1 : D v (fun w => g w * g w * f w) z = 0 := by rw [D, hm.fderiv_eq_zero]; rfl
  rw [d_mul _ hs.diff hf.diff, d_mul _ hg.diff hg.diff] at h1
  have he : g z * D v f z + 2 * D v g z * f z = 0 := by
    apply (mul_eq_zero.mp (show g z * (g z * D v f z + 2 * D v g z * f z) = 0 by
      linarith only [h1])).resolve_left hz.ne'
  have h2 := dd_max (hs.mul hf) hm v
  rw [dd_mul hs hf, dd_mul hg hg, d_mul _ hg.diff hg.diff] at h2
  have h3 := congrArg (fun x : ℝ => 4 * D v g z * x) he
  linarith only [h2, h3]

/-- Vanishes on the circle and is positive in the open disc. -/
def barrier (c : ℂ) (R : ℝ) (z : ℂ) := R^2 - ‖z - c‖^2

private theorem expand (c : ℂ) (R : ℝ) :
    barrier c R = fun z => R^2 - (z.re - c.re) * (z.re - c.re) - (z.im - c.im) * (z.im - c.im) := by
  funext z
  rw [barrier, Complex.sq_norm, Complex.normSq_apply, sub_re, sub_im]
  ring

theorem barrier_smooth (c z : ℂ) (R : ℝ) : Smooth (barrier c R) z := by
  rw [expand]
  have x : Smooth (fun t : ℂ => t.re - c.re) z := reCLM.contDiff.contDiffAt.sub contDiffAt_const
  have y : Smooth (fun t : ℂ => t.im - c.im) z := imCLM.contDiff.contDiffAt.sub contDiffAt_const
  exact (contDiffAt_const.sub (x.mul x)).sub (y.mul y)

private theorem diff_factors (L : ℂ →L[ℝ] ℝ) (a : ℝ) (v z : ℂ) :
    D v (fun w => L w - a) z = L v :=
  congrArg (fun m : ℂ →L[ℝ] ℝ => m v) (L.hasFDerivAt.sub_const a).fderiv

theorem d_barrier (c v : ℂ) (R : ℝ) : D v (barrier c R) =
    fun z => (-2 * v.re) * (z.re - c.re) + (-2 * v.im) * (z.im - c.im) := by
  funext z
  rw [expand]
  have x : Smooth (fun t : ℂ => t.re - c.re) z := reCLM.contDiff.contDiffAt.sub contDiffAt_const
  have y : Smooth (fun t : ℂ => t.im - c.im) z := imCLM.contDiff.contDiffAt.sub contDiffAt_const
  have k : Smooth (fun _ : ℂ => R^2) z := contDiffAt_const
  have hx : D v (fun t => t.re - c.re) z = v.re := diff_factors reCLM _ _ _
  have hy : D v (fun t => t.im - c.im) z = v.im := diff_factors imCLM _ _ _
  rw [d_sub v (Smooth.diff (k.sub (x.mul x))) (Smooth.diff (y.mul y)),
    d_sub v k.diff (Smooth.diff (x.mul x)), d_const, d_mul v x.diff x.diff, d_mul v y.diff y.diff, hx, hy]
  ring

theorem dd_barrier (c v z : ℂ) (R : ℝ) :
    D v (D v (barrier c R)) z = -2 * (v.re^2 + v.im^2) := by
  rw [d_barrier]
  have h := ((reCLM.hasFDerivAt (x := z)).sub_const c.re).const_mul (-2 * v.re)
  have k := ((imCLM.hasFDerivAt (x := z)).sub_const c.im).const_mul (-2 * v.im)
  have hh := congrArg (fun m : ℂ →L[ℝ] ℝ => m v) (h.add k).fderiv
  change D v _ z = (-2 * v.re) * v.re + (-2 * v.im) * v.im at hh
  exact hh.trans (by ring)

end SharpPeriods.Hodge
