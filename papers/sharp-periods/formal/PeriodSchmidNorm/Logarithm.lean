module

public import PeriodSchmidNorm.Calculus
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

/-! # Logarithmic subharmonicity and a strict barrier for the upper half-plane. -/

noncomputable section

open Set Filter Matrix Complex SharpPeriods.Exponential
open scoped Matrix.Norms.Operator ComplexOrder Topology ContDiff
namespace SharpPeriods.SchmidNorm
open Hodge
variable {r : ℕ}

variable {f : ℂ→ℝ} {z : ℂ} (hf : Smooth f z) (hp : 0<f z)

def log (f : ℂ→ℝ) (z : ℂ) := Real.log (f z)
theorem d_log (v : ℂ) (h : DifferentiableAt ℝ f z) (e : f z ≠ 0) :
    D v (log f) z = (f z)⁻¹ * D v f z :=
  congrArg (fun L : ℂ→L[ℝ]ℝ => L v) (h.hasFDerivAt.log e).fderiv

include hf hp in
theorem dd_log (v : ℂ) : D v (D v (log f)) z =
    (f z)⁻¹ * D v (D v f) z - (f z ^2)⁻¹ * (D v f z)^2 := by
  have t : D v (log f) =ᶠ[𝓝 z] fun w => (f w)⁻¹ * D v f w := by
    filter_upwards [near hf,hf.continuousAt.eventually_ne hp.ne'] with w h g
    exact d_log v h g
  have u := (hasDerivAt_inv hp.ne').comp_hasFDerivAt z hf.diff.hasFDerivAt
  have e : D v (fun w => (f w)⁻¹) z = -(f z^2)⁻¹ * D v f z :=
    congrArg (fun L : ℂ→L[ℝ]ℝ => L v) u.fderiv
  rw [d_congr v t,d_mul v (hf.diff.fun_inv hp.ne') (hf.d v).diff,e]
  ring

include hf hp in
theorem lap_log : lap (log f) z = (f z * lap f z - ((D 1 f z)^2 + (D I f z)^2)) / f z ^2 := by
  rw [lap,dd_log hf hp,dd_log hf hp,lap]
  field_simp
  ring

def penalty (z : ℂ) := z.im + Real.log z.im
def trim (f : ℂ→ℝ) (δ : ℝ) (z : ℂ) := f z + (-δ) * penalty z

theorem im_smooth : Smooth Complex.im z := imCLM.contDiff.contDiffAt
theorem im_d (u : ℂ) : D u Complex.im z = u.im := by
  change fderiv ℝ imCLM z u = _
  rw [imCLM.fderiv]
  rfl
theorem im_lap : lap Complex.im z = 0 := by
  have h (v) : D v Complex.im = fun _ => v.im := funext fun _ => im_d v
  rw [lap,h,h,d_const,d_const,add_zero]

variable (hz : z∈upper) (δ : ℝ)
include hz

theorem penalty_smooth : Smooth penalty z := im_smooth.add (im_smooth.log (ne_of_gt hz))
theorem penalty_y : D I penalty z = 1 + z.im⁻¹ := by
  change D I (fun w => w.im + log Complex.im w) z = _
  have h : Smooth (log Complex.im) z := im_smooth.log (ne_of_gt hz)
  rw [d_add I im_smooth.diff h.diff,d_log I im_smooth.diff (ne_of_gt hz),im_d,I_im,mul_one]
theorem penalty_lap : lap penalty z = -1/z.im^2 := by
  change lap (fun w => w.im + log Complex.im w) z = _
  have h : Smooth (log Complex.im) z := im_smooth.log (ne_of_gt hz)
  rw [lap_add im_smooth h,lap_log im_smooth hz,im_d,im_d,im_lap,one_im,I_im]
  ring

include hf
theorem trim_smooth : Smooth (trim f δ) z := hf.add (contDiffAt_const.mul (penalty_smooth hz))
theorem trim_y : D I (trim f δ) z = D I f z - δ * (1+z.im⁻¹) := by
  unfold trim
  have t : Smooth (fun _ : ℂ => -δ) z := contDiffAt_const
  rw [d_add I hf.diff (Smooth.diff (t.mul (penalty_smooth hz))),d_mul I t.diff (penalty_smooth hz).diff,
    d_const,penalty_y hz]
  ring

theorem trim_lap : lap (trim f δ) z = lap f z + δ/z.im^2 := by
  unfold trim
  have t : Smooth (fun _ : ℂ => -δ) z := contDiffAt_const
  rw [lap_add hf (t.mul (penalty_smooth hz)),lap_scale _ (penalty_smooth hz),penalty_lap hz]
  ring
end SharpPeriods.SchmidNorm
