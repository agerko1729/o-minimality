module

public import PeriodTubeDivision.Power
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add

@[expose] public section

/-!
# Analytic extension through the zero fiber
-/

namespace SharpPeriods.TubeDivision

open Set Function Topology Filter

set_option autoImplicit false

noncomputable section

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {f : Pair Y → ℂ} {y : Y}

theorem lift (h : AnalyticAt ℂ f (0,y)) : ∃ g : Pair Y → ℂ, AnalyticAt ℂ g (0,y) ∧
    ∀ᶠ x in 𝓝 (0,y), x.1 * g x = f x - f (flat x) := by
  obtain ⟨p,hp⟩ := h
  let b : Pair Y := (0,y)
  let q := series p
  have hq := q.hasFPowerSeriesOnBall (radius p hp.radius_pos)
  let g := fun x => q.sum (x-b)
  have ht : AnalyticAt ℂ (fun x => x-b) b := analyticAt_id.sub analyticAt_const
  refine ⟨g,hq.analyticAt.comp_of_eq ht (sub_self _),?_⟩
  have he : ∀ᶠ x : Pair Y in 𝓝 0, x.1 * q.sum x = f (b+x) - f (b+flat x) := by
    have hs := hp.eventually_hasSum
    have hu : Tendsto (flat (Y := Y)) (𝓝 0) (𝓝 0) := by
      simpa only [map_zero] using (flat (Y := Y)).continuous.tendsto 0
    filter_upwards [hs,hu.eventually hs,hq.hasFPowerSeriesAt.eventually_hasSum] with x hx hy hz
    rw [zero_add] at hz
    have h0 : p 0 (fun _ => x) = p 0 (fun _ => flat x) := congrArg _ (Subsingleton.elim _ _)
    have hw := (hasSum_nat_add_iff' 1).mpr (hx.sub hy)
    simp only [Finset.sum_range_one,h0,sub_self,sub_zero,← identity] at hw
    exact (hz.mul_left _).unique hw
  have hu : Tendsto (fun x => x-b) (𝓝 b) (𝓝 0) := by
    simpa using ht.continuousAt.tendsto
  filter_upwards [hu.eventually he] with x hx
  simpa [b,g,map_sub,flat_eq,Prod.mk_add_mk] using hx

def quotient (f : Pair Y → ℂ) (x : Pair Y) : ℂ :=
  if x.1 = 0 then deriv (fun t => f (t,x.2)) 0 else (f x - f (flat x))/x.1

theorem analytic (h : AnalyticAt ℂ f (0,y)) : AnalyticAt ℂ (quotient f) (0,y) := by
  obtain ⟨g,hg,he⟩ := lift h
  apply hg.congr
  filter_upwards [hg.eventually_analyticAt,he,he.eventually_nhds] with x hx eq hnear
  unfold quotient
  split
  · rename_i ht
    obtain ⟨z,w⟩ := x
    change z = 0 at ht
    subst z
    have hc : DifferentiableAt ℂ (fun t : ℂ => (t,w)) 0 := by fun_prop
    have hd := (hx.differentiableAt.comp 0 hc).hasDerivAt
    have hd' := ((hasDerivAt_id' (0:ℂ)).mul hd).add_const (f (0,w))
    have he' : (fun t => f (t,w)) =ᶠ[𝓝 0] (fun t => t * g (t,w) + f (0,w)) :=
      (hc.continuousAt.tendsto.eventually hnear).mono fun t hh => ((eq_sub_iff_add_eq).mp hh).symm
    simpa using (HasDerivAt.congr_of_eventuallyEq hd' he').deriv.symm
  · rename_i ht
    exact (eq_div_iff ht).mpr ((mul_comm _ _).trans eq)

def Claims : Prop :=
  ∀ (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℂ Y] (f : ℂ × Y → ℂ) (y : Y),
    AnalyticAt ℂ f (0,y) → AnalyticAt ℂ (quotient f) (0,y)

theorem verified : Claims := fun _ _ _ _ _ => analytic

end
end SharpPeriods.TubeDivision
