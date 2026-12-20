module

public import PeriodPureMarks

@[expose] public section

/-! # A smooth local replacement for the angular differential -/

noncomputable section
open Set Function Filter Complex MeasureTheory
open scoped Classical Topology ContDiff
namespace SharpPeriods.PureAngular
open PureSurface
variable {z:ℂ} {r:ℝ}

def moment (z:ℂ):Cov:=z.re • imCLM-z.im • reCLM

def gate (r s:ℝ):=s+expNegInvGlue (r^2-s)
abbrev radial (r:ℝ)(z:ℂ):=gate r (normSq z)
def spin (r:ℝ)(z:ℂ):Cov:=(radial r z)⁻¹ • moment z

theorem pos (h:0<r)(z:ℂ):0<radial r z:=by
  unfold radial gate
  rcases (normSq_nonneg z).eq_or_lt with v|v
  · rw [←v,zero_add,sub_zero];exact expNegInvGlue.pos_of_pos (sq_pos_of_pos h)
  exact add_pos_of_pos_of_nonneg v (expNegInvGlue.nonneg _)

theorem gate_smooth (r:ℝ):ContDiff ℝ 1 (gate r):=
  contDiff_id.add ((expNegInvGlue.contDiff (n:=1)).comp (contDiff_const.sub contDiff_id))

theorem sq :ContDiff ℝ 1 (normSq:ℂ→ℝ):=
  (reCLM.contDiff.mul reCLM.contDiff).add (imCLM.contDiff.mul imCLM.contDiff)

theorem base :ContDiff ℝ 1 moment:=
  (reCLM.contDiff.smul contDiff_const).sub (imCLM.contDiff.smul contDiff_const)

theorem smooth (h:0<r):ContDiff ℝ 1 (spin r):=
  (((gate_smooth r).comp sq).inv (fun x=>(pos h x).ne')).smul base

theorem scalar {s:ℝ} : HasDerivAt (gate r) (1-deriv expNegInvGlue (r^2-s)) s:=by
  have h:ContDiff ℝ 1 expNegInvGlue:=expNegInvGlue.contDiff
  have t:=(hasDerivAt_id s).add (((h.differentiable one_ne_zero _).hasDerivAt).comp s
    ((hasDerivAt_const s (r^2)).sub (hasDerivAt_id s)))
  change HasDerivAt (gate r) (1+deriv expNegInvGlue (r^2-s)*(0-1)) s at t
  rwa [zero_sub,mul_neg_one,←sub_eq_add_neg] at t

theorem grad (z:ℂ):HasFDerivAt (normSq:ℂ→ℝ)
    (z.re • reCLM+z.re • reCLM+(z.im • imCLM+z.im • imCLM)) z:=
  (reCLM.hasFDerivAt.mul reCLM.hasFDerivAt).add (imCLM.hasFDerivAt.mul imCLM.hasFDerivAt)

theorem twist (z:ℂ):curl moment z=2:=by
  let h:=reCLM.smulRight imCLM-imCLM.smulRight reCLM
  change curl (h:ℂ→Cov) z=_
  rw [curl,h.fderiv]
  norm_num [h]

end SharpPeriods.PureAngular
