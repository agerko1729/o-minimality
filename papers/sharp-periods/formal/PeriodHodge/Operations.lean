module

public import PeriodHodge.Wirtinger
public import PeriodGeometry.MatrixExp
public import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic.Abel

@[expose] public section

/-!
# Trace and adjoint in a flat frame

The trace is complex linear. Conjugate transpose, being anti-linear,
interchanges the two Wirtinger operators.
-/

noncomputable section

open Matrix Complex SharpPeriods.Exponential
open scoped Matrix.Norms.Operator

namespace SharpPeriods.Hodge

variable {r : ℕ} {X : ℂ → Mat r} {z : ℂ}

private def tr (r : ℕ) : Mat r →L[ℝ] ℂ := (traceLinearMap (Fin r) ℝ ℂ).toContinuousLinearMap

private def adj (r : ℕ) : Mat r →L[ℝ] Mat r :=
  LinearMap.toContinuousLinearMap {
    toFun := conjTranspose
    map_add' := conjTranspose_add
    map_smul' := fun c x => by rw [conjTranspose_smul, star_trivial]; rfl }

theorem Smooth.trace (hf : Smooth X z) : Smooth (fun w => (X w).trace) z :=
  (tr r).contDiff.contDiffAt.comp _ hf

theorem Smooth.star (hf : Smooth X z) : Smooth (fun w => (X w)ᴴ) z :=
  (adj r).contDiff.contDiffAt.comp _ hf

theorem Smooth.real {f : ℂ → ℂ} (hf : Smooth f z) : Smooth (fun w => (f w).re) z :=
  reCLM.contDiff.contDiffAt.comp _ hf

theorem d_re {f : ℂ → ℂ} (hf : DifferentiableAt ℝ f z) (v : ℂ) :
    D v (fun w => (f w).re) z = (D v f z).re := d_map _ reCLM hf

theorem lap_re {f : ℂ → ℂ} (hf : Smooth f z) :
    lap (fun w => (f w).re) z = (lap f z).re := by
  have h (v : ℂ) : D v (D v (fun w => (f w).re)) z = (D v (D v f) z).re := by
    have e : D v (fun w => (f w).re) =ᶠ[nhds z] fun w => (D v f w).re := by
      filter_upwards [(hf.of_le (m := 1) (by simp)).eventually (by simp)] with _ h
      exact d_re (h.differentiableAt one_ne_zero) _
    rw [d_congr _ e, d_re (hf.d v).diff]
  simp only [lap, h, add_re]

theorem d_trace (v : ℂ) (hf : Smooth X z) :
    D v (fun w => (X w).trace) z = (D v X z).trace := d_map _ (tr r) hf.diff

theorem w_trace (s : ℂ) (hf : Smooth X z) :
    W s (fun w => (X w).trace) z = (W s X z).trace := by
  simp only [W, d_trace _ hf, trace_add, trace_smul]

theorem d_star (v : ℂ) (hf : Smooth X z) :
    D v (fun w => (X w)ᴴ) z = (D v X z)ᴴ := d_map _ (adj r) hf.diff

theorem w_star (s : ℂ) (hf : Smooth X z) :
    W s (fun w => (X w)ᴴ) z = (W (star s) X z)ᴴ := by
  simp only [W, d_star _ hf, conjTranspose_add, conjTranspose_smul, star_star]

def bracket (X Y : Mat r) := X * Y - Y * X

theorem Smooth.bracket {Y : ℂ → Mat r} (hx : Smooth X z) (hy : Smooth Y z) :
    Smooth (fun w => bracket (X w) (Y w)) z :=
  (hx.mul hy).sub (hy.mul hx)

theorem w_bracket {Y : ℂ → Mat r} (s : ℂ) (hx : Smooth X z) (hy : Smooth Y z) :
    W s (fun w => bracket (X w) (Y w)) z =
      bracket (X z) (W s Y z) + bracket (W s X z) (Y z) := by
  unfold bracket
  rw [w_sub _ (Smooth.diff (hx.mul hy)) (Smooth.diff (hy.mul hx)),
    w_mul _ hx.diff hy.diff, w_mul _ hy.diff hx.diff]
  abel

theorem trace_bracket (A B C : Mat r) :
    (bracket A B * C).trace = (A * bracket B C).trace := by
  rw [bracket, bracket, sub_mul, mul_sub, trace_sub, trace_sub,
    mul_assoc A B, mul_assoc B A, trace_mul_comm B, mul_assoc]

end SharpPeriods.Hodge
