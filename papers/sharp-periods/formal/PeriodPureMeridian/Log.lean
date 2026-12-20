module

public import PeriodPureMeridian.Jump

@[expose] public section

/-! # The singular differential of the logarithm -/

noncomputable section
open Set Function Filter CategoryTheory Complex
open scoped Classical Topology
namespace SharpPeriods.PureMeridian
open PureSurface PureCup PureDisk PureGerms Cycles.Chains Cycles.Transport
variable {X:TopCat.{0}} {x:X} {f g:Raw X 1}

namespace Disk
variable (D:Disk X)

abbrev unitPeriod :ℂ:=2*Real.pi*I
theorem unitPeriod_ne_zero :unitPeriod≠0:=mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero

def branch (b:Bool) (x:X):=log (dir b*D.v x)

theorem logDeriv {b:Bool}{z:ℂ}(k:z∈(D.side b).source):HasDerivAt (D.branch b ∘ D.c) (z-D.a)⁻¹ z:=by
  have t:dir b*(z-D.a)∈slitPlane:=k.2
  have u:dir b≠0:=left_ne_zero_of_mul (slitPlane_ne_zero t)
  have h:HasDerivAt (fun y=>log (dir b*(y-D.a))) (z-D.a)⁻¹ z:=by
    have p:=(AlgebraicBundleThom.dlog t).comp z (((hasDerivAt_id z).sub_const D.a).const_mul (dir b))
    rwa [mul_one,mul_inv_rev,mul_assoc,inv_mul_cancel₀ u,mul_one] at p
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [D.c.open_source.mem_nhds k.1] with w hw
  simp only [comp_apply,branch,v,D.c.left_inv hw]

theorem analytic {b:Bool}{z:ℂ}(k:z∈(D.side b).source):AnalyticAt ℂ (D.branch b ∘ D.c) z:=by
  exact DifferentiableOn.analyticAt (fun _ h=>(D.logDeriv h).differentiableAt.differentiableWithinAt)
    ((D.side b).open_source.mem_nhds k)

theorem equalBranch {a b:Bool}{x:X}(h:x∈(D.side a).target)(k:x∈(D.side b).target):
    Same x (D.branch a) (D.branch b):=by
  refine PurePositive.local_constant (f:=D.branch a-D.branch b) h.1 ?_
  filter_upwards [(D.side a).open_source.mem_nhds ((D.side a).map_target h),
    (D.side b).open_source.mem_nhds ((D.side b).map_target k)] with z r s
  have d:HasDerivAt ((D.branch a-D.branch b) ∘ D.c) 0 z:=by
    have l:=(D.logDeriv r).sub (D.logDeriv s)
    rwa [sub_self] at l
  exact ⟨d.differentiableAt,d.deriv⟩

def choose (x:X):Bool:=decide (x∈(D.side true).target)
abbrev germ (x:X):X→ℂ:=D.branch (D.choose x)
theorem chosen {x:X}(hx:x∈D.U):x∈(D.side (D.choose x)).target:=by
  rw [←D.cover] at hx
  by_cases t:x∈(D.side true).target
  · simp [choose,t]
  simpa [choose,t] using hx.resolve_left t

theorem same {x:X}(h:x∈D.U):∀ᶠy in 𝓝 x,Same y (D.germ x) (D.germ y):=by
  filter_upwards [(D.side (D.choose x)).open_target.mem_nhds (D.chosen h)] with y hy
  exact D.equalBranch hy (D.chosen (D.mem _ hy))

theorem opens :IsOpen D.U:=by rw [←D.cover];exact (D.side true).open_target.union (D.side false).open_target

theorem exists_log :∃ f,ClosedIn D.U f ∧ ∀x∈D.U,Near f x (D.germ x):=glueIn D.opens D.germ fun _ h=>D.same h
def differential:Raw X 1:=D.exists_log.choose
theorem closed :ClosedIn D.U D.differential:=D.exists_log.choose_spec.1
theorem close {x:X}(h:x∈D.U):Near D.differential x (D.germ x):=D.exists_log.choose_spec.2 x h

theorem onSide (b):Pulls D.differential (D.branch b) (D.side b).target:=
  pulls (D.closed.mono (D.mem b)) fun _ h=>(D.close (D.mem b h)).change (D.equalBranch (D.chosen (D.mem b h)) h)

end Disk
end SharpPeriods.PureMeridian
