module

public import PeriodCurveTest.Meromorphic
public import PeriodCurveTest.Derivatives

@[expose] public section

/-!
# The analytic Euler derivative on meromorphic representatives
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.CurveTest

open scoped BigOperators
open SharpPeriods.Lattice

open scoped Topology
open Filter HolomorphicGerm

namespace DiscGerm

def differential : RingDerivative K := ⟨(derivative 0).extended,(derivative 0).mul⟩

def euler := scale differential (inc X)

theorem differential_inc (u : O) : differential.op (inc u) = inc ((derivative 0).op u) :=
  (derivative 0).value_embed u

theorem euler_X : euler.op (inc X) = inc X := by
  change inc X * differential.op (inc X) = _
  rw [differential_inc,diff_X,map_one,mul_one]

theorem euler_const (c : ℂ) : euler.op (inc (constant c)) = 0 := by
  change inc X * differential.op (inc (constant c)) = _
  rw [differential_inc,show (derivative 0).op (constant c) = 0 from partial_constant 0 c,map_zero,mul_zero]

theorem localize {p : ℂ → Prop} (h : ∀ᶠ z in 𝓝[≠] 0, p z) : ∀ᶠ z in 𝓝[≠] 0, ∀ᶠ w in 𝓝 z, p w := by
  have he := eventually_eventually_nhds.mpr (eventually_nhdsWithin_iff.mp h)
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz hn
  exact (hz.and (isOpen_compl_singleton.mem_nhds hn)).mono fun _ hu => hu.1 hu.2

theorem Rep.derivative_reg (a : O) : Rep (inc ((derivative 0).op a)) (deriv (eval a)) := by
  have he := of_deriv (eval_analytic a)
  rw [of_eval] at he
  rw [he]
  exact Rep.analytic _

theorem Rep.diff {x : K} {f : ℂ → ℂ} (h : Rep x f) : Rep (differential.op x) (deriv f) := by
  obtain ⟨a,b,hb,hx⟩ := RingDerivative.pair x
  let v := fn (differential.op x)
  have hv : Rep (differential.op x) v := fn_rep _
  have he : ∀ᶠ z in 𝓝[≠] 0, (f * eval b) =ᶠ[𝓝 z] eval a :=
    localize ((h.mul (Rep.regular b)).eq (Rep.regular a) hx)
  have hd := ((hv.mul (Rep.regular b)).add (h.mul (Rep.derivative_reg b))).eq
    (Rep.derivative_reg a) ((derivative 0).rule x a b hx)
  refine hv.congr ?_
  filter_upwards [he,hd,(Rep.regular b).ne hb,h.meromorphic.eventually_analyticAt,
    (eval_analytic b).eventually_analyticAt.filter_mono nhdsWithin_le_nhds] with z he hd hn hf hg
  have hs := he.deriv_eq
  change deriv (f * eval b) z = _ at hs
  rw [deriv_mul hf.differentiableAt hg.differentiableAt] at hs
  exact mul_right_cancel₀ hn (add_right_cancel (hd.trans hs.symm))

theorem Rep.logarithmic {x : K} {f : ℂ → ℂ} (h : Rep x f) :
    Rep (euler.op x) (fun z => z * deriv f z) := Rep.parameter.mul h.diff

end DiscGerm

end SharpPeriods.CurveTest
