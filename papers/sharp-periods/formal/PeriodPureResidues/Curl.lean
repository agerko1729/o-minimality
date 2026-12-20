module

public import PeriodPureResidues.Spin

@[expose] public section

/-! # Positivity and support of the curvature density -/

noncomputable section
open Set Function Filter Complex MeasureTheory
open scoped Classical Topology ContDiff
namespace SharpPeriods.PureAngular
open PureSurface
variable {z:ℂ} {r:ℝ}

theorem product (h:0<r) (z:ℂ):
    radial r z ^ 2*curl (spin r) z=2*(expNegInvGlue (r^2-normSq z)+normSq z*deriv expNegInvGlue (r^2-normSq z)):=by
  let d:=deriv expNegInvGlue (r^2-normSq z)
  have p:= (scalar (r:=r)).comp_hasFDerivAt z (grad z)
  have k: (fun z=>radial r z • spin r z)=moment:=by
    funext x;rw [spin,smul_smul,mul_inv_cancel₀ (pos h _).ne',one_smul]
  have b:=curl_smul p.differentiableAt ((smooth h).differentiable one_ne_zero z)
  change curl (fun z=>radial r z • spin r z) z=radial r z*curl (spin r) z + wedge _ _ at b
  rw [k,twist,p.fderiv] at b
  change 2=radial r z*curl (spin r) z+
    wedge ((1-d) • (z.re • reCLM+z.re • reCLM+(z.im • imCLM+z.im • imCLM))) (spin r z) at b
  simp only [wedge,spin,moment,add_apply,sub_apply,smul_apply,reCLM_apply,imCLM_apply,one_im,one_re,
    I_re,I_im,smul_eq_mul,mul_zero,mul_one,zero_add,add_zero,sub_zero,zero_sub] at b
  field_simp [(pos h z).ne'] at b
  change _=2*(expNegInvGlue (r^2-normSq z)+normSq z*d)
  unfold radial gate at b ⊢
  rw [normSq_apply] at b ⊢
  linear_combination -b

theorem nonneg (h:0<r)(z:ℂ):0≤curl (spin r) z:=by
  apply nonneg_of_mul_nonneg_right _ (sq_pos_of_pos (pos h z))
  rw [product h]
  exact mul_nonneg zero_le_two (add_nonneg (expNegInvGlue.nonneg _)
    (mul_nonneg (normSq_nonneg _) expNegInvGlue.monotone.deriv_nonneg))

theorem center (h:0<r):0<curl (spin r) 0:=by
  apply pos_of_mul_pos_right _ (sq_nonneg (radial r 0))
  rw [product h,map_zero,sub_zero,zero_mul,add_zero]
  exact mul_pos zero_lt_two (expNegInvGlue.pos_of_pos (sq_pos_of_pos h))

theorem outside (h:0<r) (w:r<‖z‖):curl (spin r) z=0:=by
  have d:r^2<normSq z:=by rw [←Complex.sq_norm];nlinarith
  have e:expNegInvGlue=ᶠ[𝓝 (r^2-normSq z)] fun _=>0:=
    (gt_mem_nhds (sub_neg.mpr d)).mono fun _ k=>expNegInvGlue.zero_of_nonpos k.le
  have p:=product h z
  rw [e.eq_of_nhds,e.deriv_eq,deriv_const,mul_zero,add_zero,mul_zero] at p
  exact (mul_eq_zero.mp p).resolve_left (pow_ne_zero _ (pos h z).ne')

theorem integral_pos (h:0<r):0<∫z,curl (spin r) z:=by
  obtain ⟨c,t⟩:=integrable (isCompact_closedBall (0:ℂ) r) (fun _ _=>curl_cont (smooth h).contDiffAt)
    (fun _ k=>outside h (by simpa using k))
  exact integral_pos_of_integrable_nonneg_nonzero c t (nonneg h) (center h).ne'

end SharpPeriods.PureAngular
