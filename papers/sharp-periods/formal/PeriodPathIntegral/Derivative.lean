module

public import PeriodPathCocycles.Period
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

@[expose] public section

/-!
# The derivative of any continuous logarithmic lift
-/

noncomputable section

namespace SharpPeriods.PathIntegral

open Set Function Filter PathCocycles
open scoped Topology
set_option autoImplicit false


theorem logarithm {f g : ℝ → ℂ} {t : ℝ} {v : ℂ} (h : HasDerivAt f v t)
    (k : ContinuousAt g t) (e : ∀ᶠ x in 𝓝 t,Complex.exp (g x)=f x) :
    HasDerivAt g (v/f t) t := by
  have u := e.self_of_nhds
  have hn : f t≠0 := u ▸ Complex.exp_ne_zero _
  have a : ContinuousAt (fun x => (g x-g t).im) t :=
    Complex.continuous_im.continuousAt.comp (k.sub continuousAt_const)
  have lo := continuousAt_const.eventually_lt a (show -Real.pi<(g t-g t).im by simp [Real.pi_pos])
  have hi := a.eventually_lt continuousAt_const (show (g t-g t).im<Real.pi by simp [Real.pi_pos])
  have eq : g =ᶠ[𝓝 t] (fun x => Complex.log (f x/f t)+g t) := by
    filter_upwards [lo,hi,e] with x hx hx' ex
    rw [← ex,← u,← Complex.exp_sub,Complex.log_exp hx hx'.le,sub_add_cancel]
  have hp : f t/f t ∈ Complex.slitPlane := (div_self hn).symm ▸ Complex.one_mem_slitPlane
  have hh := ((h.div_const (f t)).clog_real hp).add_const (g t)
  rw [div_self hn,div_one] at hh
  exact hh.congr_of_eventuallyEq eq


end SharpPeriods.PathIntegral
