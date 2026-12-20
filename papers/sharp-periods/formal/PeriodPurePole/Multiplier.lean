module

public import PeriodPurePole.Order

@[expose] public section

/-! # Residue of a multiplied logarithmic derivative -/

noncomputable section
open Set Function Filter CategoryTheory Complex
open scoped Classical Topology
namespace SharpPeriods.PurePole
open PureLogarithm
variable {f g:ℂ→ℂ}{z:ℂ}

theorem Order.derivative {n:ℕ}(v:Order f z n):∃k,AnalyticAt ℂ k z ∧
    ∀ᶠw in 𝓝 z,w≠z → f w≠0 ∧ deriv f w / f w = k w + n/(w-z):=by
  obtain ⟨u,h,e,t⟩:=v
  refine ⟨deriv u/u,h.deriv.div h e,?_⟩
  filter_upwards [t,h.eventually_analyticAt,h.continuousAt.eventually_ne e,eventually_mem_nhds_iff.mpr t] with w p b c d l
  have a:w-z≠0:=sub_ne_zero.mpr l
  have g:=((((hasDerivAt_id w).sub_const z).pow n).mul b.differentiableAt.hasDerivAt).congr_of_eventuallyEq d
  refine ⟨by rw [p];exact mul_ne_zero (pow_ne_zero _ a) c,?_⟩
  rw [g.deriv,p]
  change ((n:ℂ)*(w-z)^(n-1)*1*u w+(w-z)^n*deriv u w)/((w-z)^n*u w)=deriv u w/u w+n/(w-z)
  cases n with
  | zero=>simp
  | succ n=>rw [Nat.succ_sub_one,pow_succ];field_simp;ring

def Simple (f:ℂ→ℂ)(z c:ℂ):=
  ∃u,AnalyticAt ℂ u z ∧ ∀ᶠw in 𝓝 z,w≠z→f w=u w+c/(w-z)

theorem Simple.mul {c:ℂ}(t:Simple f z c)(h:AnalyticAt ℂ g z):Simple (g*f) z (g z*c):=by
  obtain ⟨k,v,w⟩:=t
  obtain ⟨a,p,d⟩:=slope h
  refine ⟨fun y=>g y*k y+a y*c,(h.mul v).add (p.mul analyticAt_const),?_⟩
  filter_upwards [d,w] with y hy e n
  have u:=sub_ne_zero.mpr n
  simp only [Pi.mul_apply,e n,hy]
  field_simp;ring

theorem Order.log {n:ℕ}(v:Order f z n)(h:AnalyticAt ℂ g z):
    Simple (fun y=>g y*(deriv f y/f y)) z (g z*n):=by
  obtain ⟨k,a,e⟩:=v.derivative
  have s:Simple (fun y=>deriv f y/f y) z n:=⟨k,a,e.mono fun _ l b=>(l b).2⟩
  exact s.mul h

end SharpPeriods.PurePole
