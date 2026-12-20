module

public import PeriodSchmidGeometric.Theorem
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-!
# Exponential approach to the puncture dominates every integral power
-/

noncomputable section

namespace SharpPeriods.SchmidDisc

open Set Function Filter Matrix AlgebraicGeometry AlgebraicBundle GeometricPeriods DeligneGeometry
open BoundaryTransport (Tube H W loop)
open SchmidGeometric (Frame bar low high)
open Exponential (Mat turn)
open Hodge (Vec)
open BoundaryMixed (weights limit Solution)
open RelativeBetti.Monodromy (upper)
open scoped Schemes Classical Topology Matrix.Norms.Operator
set_option autoImplicit false

variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {l : ℕ} {k : ℕ → ℤ} {d : ℤ} {c : ℝ}
  (T : MixedFlags.System P l k) (D : PerversePeriods.Realization P d) (h : MixedFlags.Accepted T D)
  (C : Chart D.image.M) (G : Tube C.ring c) (Y : Solution D C G.toGerm c)
  {e : ℕ} {he : 0<e} (Q : BoundaryLattice.Chart (BoundaryDisc.ramify Y he) {0})
  {z : ℂ} (a : Path z (z+1)) (ha : upper a)


abbrev ray (c : ℝ) (e : ℕ) (t : ℝ) := SchmidGeometric.parameter c e (SchmidPure.height t)

theorem ray_eq (t : ℝ) : ray c e t=↑(Real.exp (c/e)*Real.exp (-(2*Real.pi)*t^2)) := by
  unfold ray SchmidGeometric.parameter SchmidGeometric.coord Arc.logCoord turn SchmidPure.height
  rw [← Real.exp_add,Complex.ofReal_exp]
  congr 1
  push_cast
  linear_combination 2*(Real.pi:ℂ)*(t:ℂ)^2 * Complex.I_sq

theorem rapid (b : ℤ) : Tendsto (fun t : ℝ => ((t^b:ℝ):ℂ)*ray c e t) atTop (𝓝 0) := by
  have p : 0<2*Real.pi := by positivity
  have x := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (b:ℝ) _ p
  simp only [Real.rpow_intCast] at x
  have u : Tendsto (fun t : ℝ => t^b * Real.exp (-(2*Real.pi)*t^2)) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ x
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
      positivity
    filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (by nlinarith) (neg_nonpos.mpr p.le))) (by positivity)
  have w := Complex.continuous_ofReal.continuousAt.tendsto.comp (u.const_mul (Real.exp (c/e)))
  rw [mul_zero,Complex.ofReal_zero] at w
  refine w.congr' (.of_forall fun t => ?_)
  simp only [Function.comp_apply]
  rw [ray_eq,← Complex.ofReal_mul,mul_left_comm]

theorem arrives : Tendsto (ray c e) atTop (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,.of_forall fun t => Complex.exp_ne_zero _⟩
  simpa using rapid (c := c) (e := e) 0

theorem fast {r : ℕ} {v : ℂ → Vec r} (u : AnalyticAt ℂ v 0) :
    SchmidScale.Fast (v ∘ ray c e) (v 0) := by
  intro j
  have w := u.differentiableAt.hasDerivAt.tendsto_slope.comp (arrives (c := c) (e := e))
  have p := (rapid (c := c) (e := e) j).smul w
  rw [zero_smul] at p
  refine p.congr' (.of_forall fun t => ?_)
  have m : ray c e t≠0 := Complex.exp_ne_zero _
  simp only [Function.comp_apply,slope,sub_zero,vsub_eq_sub,smul_smul,mul_assoc,mul_inv_cancel₀ m,mul_one]


end SharpPeriods.SchmidDisc
