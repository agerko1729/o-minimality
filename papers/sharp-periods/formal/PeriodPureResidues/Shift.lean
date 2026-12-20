module

public import PeriodPureResidues.Curl

@[expose] public section

/-! # Agreement with the logarithmic derivative outside a smaller disk -/

noncomputable section
open Set Function Filter Complex MeasureTheory
open scoped Classical Topology ContDiff
namespace SharpPeriods.PureAngular
open PureSurface
variable {z:ℂ} {r:ℝ}

def turn (a:ℂ) (r:ℝ) :ℂ→Cov:=fun z=>spin r (z-a)

theorem turn_smooth (h:0<r)(a:ℂ):ContDiff ℝ 1 (turn a r):=(smooth h).comp (contDiff_id.sub contDiff_const)

theorem shift (a:ℂ)(h:0<r):curl (turn a r) z=curl (spin r) (z-a):=by
  have p:=((smooth h).differentiable one_ne_zero (z-a)).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const a)
  change HasFDerivAt (turn a r) _ z at p
  simp only [curl,p.fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply]

theorem circle (h:0<r)(t:r<‖z‖)(u:ℂ):spin r z u = (u*z⁻¹).im:=by
  have e:radial r z=normSq z:=by
    unfold radial gate
    rw [expNegInvGlue.zero_of_nonpos (by rw [←Complex.sq_norm];nlinarith),add_zero]
  simp only [spin,e,moment,smul_apply,sub_apply,imCLM_apply,reCLM_apply,smul_eq_mul,mul_im,inv_re,inv_im,div_eq_mul_inv]
  ring

variable {X:TopCat.{0}} (D:PureMeridian.Disk X) {b:Bool}

theorem localForm (h:0<r)(t:r<‖z-D.a‖)(p:z∈(D.side b).source):
    fderiv ℝ (im ∘ D.branch b ∘ D.c) z=turn D.a r z:=by
  have d:=D.logDeriv p
  have a:=d.differentiableAt
  change fderiv ℝ (imCLM ∘ D.branch b ∘ D.c) z=_
  rw [fderiv_comp _ imCLM.differentiableAt (a.restrictScalars ℝ),imCLM.fderiv,a.fderiv_restrictScalars ℝ]
  ext u
  change (fderiv ℂ (D.branch b ∘ D.c) z u).im=spin r (z-D.a) u
  rw [circle h t,←d.deriv,←fderiv_apply_one_eq_deriv,←smul_eq_mul,←map_smul,smul_eq_mul,mul_one]

end SharpPeriods.PureAngular
