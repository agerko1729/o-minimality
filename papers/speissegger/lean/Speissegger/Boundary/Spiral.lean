module

public import Speissegger.BoundaryQuestion
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Explicit spiral and uniqueness in physical time -/

@[expose] public section
noncomputable section
open Set Real
namespace Speissegger.Boundary
open Question

set_option autoImplicit false

def radius (ε t : ℝ) := exp (ε^2*t)

def path (ε t : ℝ) : Plane := (ε+radius ε t*cos t, radius ε t*sin t)

theorem path_start (ε : ℝ) : path ε 0 = inlet ε := by simp [path,radius,inlet,add_comm]

theorem path_deriv (ε t : ℝ) : HasDerivAt (path ε) (velocity ε (path ε t)) t := by
  have hr : HasDerivAt (radius ε) (radius ε t * ε^2) t := by
    unfold radius
    simpa using ((hasDerivAt_id' t).const_mul (ε^2)).exp
  have hx := (hr.mul (hasDerivAt_cos t)).const_add ε
  have hy := hr.mul (hasDerivAt_sin t)
  apply (hx.prodMk hy).congr_deriv
  ext <;> dsimp [velocity,path] <;> ring

theorem path_regular (ε t : ℝ) : velocity ε (path ε t) ≠ 0 := by
  intro h
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  change ε^2 * (ε + radius ε t * cos t - ε) - radius ε t * sin t = 0 at hx
  change ε + radius ε t * cos t - ε + ε^2 * (radius ε t * sin t) = 0 at hy
  have he : (1+(ε^2)^2) * (radius ε t * cos t) = 0 := by
    linear_combination hy + ε^2 * hx
  have hc : cos t = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (by positivity))).resolve_left
    (exp_ne_zero _)
  have hs : sin t = 0 := by simpa [hc,radius] using hx
  have := sin_sq_add_cos_sq t
  rw [hs,hc] at this
  norm_num at this

def error (ε : ℝ) (u v : ℝ → Plane) (t : ℝ) :=
  exp ((-2*ε^2)*t) * (((u t).1-(v t).1)^2+((u t).2-(v t).2)^2)

theorem stationary {ε t : ℝ} {u v : ℝ → Plane}
    (hu : HasDerivAt u (velocity ε (u t)) t) (hv : HasDerivAt v (velocity ε (v t)) t) :
    HasDerivAt (error ε u v) 0 t := by
  have hx : HasDerivAt (fun s => (u s).1-(v s).1)
      ((velocity ε (u t)).1-(velocity ε (v t)).1) t := by
    simpa using (hu.sub hv).hasFDerivAt.fst.hasDerivAt
  have hy : HasDerivAt (fun s => (u s).2-(v s).2)
      ((velocity ε (u t)).2-(velocity ε (v t)).2) t := by
    simpa using (hu.sub hv).hasFDerivAt.snd.hasDerivAt
  have he := (((hasDerivAt_id' t).const_mul (-2*ε^2)).exp).mul ((hx.pow 2).add (hy.pow 2))
  apply he.congr_deriv
  dsimp [velocity]
  ring

theorem path_unique {ε T : ℝ} {u : ℝ → Plane}
    (hu : ∀ t ∈ Icc 0 T, HasDerivAt u (velocity ε (u t)) t) (h₀ : u 0 = inlet ε) :
    EqOn u (path ε) (Icc 0 T) := by
  have hd t (ht : t ∈ Icc 0 T) := stationary (hu t ht) (path_deriv ε t)
  intro t ht
  have h := constant_of_has_deriv_right_zero
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (mem_Icc_of_Ico hx)).hasDerivWithinAt) t ht
  have hz : error ε u (path ε) 0 = 0 := by simp [error,h₀,path_start]
  rw [hz] at h
  have hh := (mul_eq_zero.mp h).resolve_left (exp_ne_zero _)
  have hx := sq_nonneg ((u t).1 - (path ε t).1)
  have hy := sq_nonneg ((u t).2 - (path ε t).2)
  exact Prod.ext (sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)))
    (sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)))

end Speissegger.Boundary
