module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

/-!
# Real derivatives on a complex curve

We take directional derivatives in the constant source frame
`1,I`. The calculus applies also to noncommutative targets.
-/

noncomputable section

open Complex Filter
open scoped ContDiff Topology

namespace SharpPeriods.Hodge

section Real

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

abbrev Smooth (f : ℂ → V) (z : ℂ) : Prop := ContDiffAt ℝ ∞ f z

def D (v : ℂ) (f : ℂ → V) (z : ℂ) := fderiv ℝ f z v

def lap (f : ℂ → V) (z : ℂ) := D 1 (D 1 f) z + D I (D I f) z

variable {f g : ℂ → V} {z : ℂ}

theorem Smooth.diff (h : Smooth f z) : DifferentiableAt ℝ f z := h.differentiableAt (by simp)

theorem Smooth.d (h : Smooth f z) (v : ℂ) : Smooth (D v f) z :=
  (h.fderiv_right (by simp)).clm_apply contDiffAt_const

theorem d_congr (v : ℂ) (h : f =ᶠ[𝓝 z] g) : D v f z = D v g z := by
  rw [D, h.fderiv_eq]; rfl

theorem d_const (v : ℂ) (c : V) (z : ℂ) : D v (fun _ => c) z = 0 := by
  simp [D]

theorem d_neg (v : ℂ) (f : ℂ → V) (z : ℂ) : D v (fun w => -f w) z = -D v f z := by
  rw [D, fderiv_fun_neg]; rfl

theorem d_add (v : ℂ) (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    D v (fun w => f w + g w) z = D v f z + D v g z := by
  rw [D, fderiv_fun_add hf hg]; rfl

theorem d_sub (v : ℂ) (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    D v (fun w => f w - g w) z = D v f z - D v g z := by
  rw [D, fderiv_fun_sub hf hg]; rfl

theorem d_map (v : ℂ) (L : V →L[ℝ] W) (hf : DifferentiableAt ℝ f z) :
    D v (fun w => L (f w)) z = L (D v f z) :=
  congrArg (fun u : ℂ →L[ℝ] W => u v) (L.hasFDerivAt.comp z hf.hasFDerivAt).fderiv

theorem dd (v u : ℂ) (hf : Smooth f z) :
    D v (D u f) z = fderiv ℝ (fderiv ℝ f) z v u :=
  d_map v (ContinuousLinearMap.apply ℝ V u) (Smooth.diff (hf.fderiv_right (by simp)))

theorem dd_comm (v u : ℂ) (hf : Smooth f z) : D v (D u f) z = D u (D v f) z := by
  rw [dd v u hf, dd u v hf]
  exact hf.isSymmSndFDerivAt (by simp) v u

theorem line_deriv (z v : ℂ) {t : ℝ} (hf : DifferentiableAt ℝ f (z + t • v)) :
    HasDerivAt (fun s => f (z + s • v)) (D v f (z + t • v)) t := by
  have h := ((hasDerivAt_id' t).smul_const v).const_add z
  rw [one_smul] at h
  exact hf.hasFDerivAt.comp_hasDerivAt t h

end Real

section Product

variable {V : Type*} [NormedRing V] [NormedAlgebra ℝ V] {f g : ℂ → V} {z : ℂ}

theorem d_mul (v : ℂ) (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    D v (fun w => f w * g w) z = f z * D v g z + D v f z * g z := by
  change (fderiv ℝ (f * g) z) v = _
  rw [fderiv_mul' hf hg]
  rfl

end Product

end SharpPeriods.Hodge
