module

public import PeriodMarkedDisc.Factor
public import PeriodCurveTest.Differentiation
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Holomorphic logarithmic derivative and integral residue of a meromorphic unit
-/

noncomputable section

namespace SharpPeriods.MarkedDisc

open Set Function Filter MarkedLine MarkedMotion
open RelativeBetti.Monodromy (left punctured parameter translate Lifted periodic)
open scoped Topology
set_option autoImplicit false


open CurveTest CurveTest.DiscGerm
open scoped CurveTest CurveTest.DiscGerm

namespace Factor
variable {f : ℂ → ℂ} (a : Factor f)

def regular (z : ℂ) := (a.order:ℂ)+z * deriv a.part z
theorem analytic : AnalyticAt ℂ a.regular 0 :=
  analyticAt_const.add (analyticAt_id.mul a.holomorphic.deriv)
def coefficient : O := ofAnalytic a.analytic

theorem logarithmic : (fun z => z * deriv f z / f z) =ᶠ[𝓝[≠] (0:ℂ)] a.regular := by
  have he : ∀ᶠ z in 𝓝[≠] (0:ℂ), f =ᶠ[𝓝 z] (fun w => w^a.order * Complex.exp (a.part w)) := by
    have h := (eventually_nhdsWithin_iff.mp a.equal).eventually_nhds
    filter_upwards [h.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz ne
    exact Eventually.mp (isOpen_compl_singleton.mem_nhds ne) hz
  filter_upwards [he,self_mem_nhdsWithin,
    a.holomorphic.eventually_analyticAt.filter_mono nhdsWithin_le_nhds] with z e n l
  have hn : z≠0 := n
  have hd := (hasDerivAt_zpow a.order z (.inl hn)).fun_mul l.differentiableAt.hasDerivAt.cexp
  rw [e.deriv_eq,e.self_of_nhds,hd.deriv,zpow_sub₀ hn,zpow_one,regular]
  field_simp

theorem residue : HolomorphicGerm.origin a.coefficient=(a.order:ℂ) :=
  show (a.order:ℂ)+0*_= _ by simp

theorem agrees {x : K} (hp : Rep x f) (hx : x≠0) :
    euler.op x/x=inc a.coefficient :=
  ((Rep.parameter.mul hp.diff).div hp hx).unique ((Rep.analytic a.analytic).congr a.logarithmic.symm)

theorem independent (b : Factor f) : a.coefficient=b.coefficient ∧ a.order=b.order := by
  have p := (Rep.analytic a.analytic).unique ((Rep.analytic b.analytic).congr
    (b.logarithmic.symm.trans a.logarithmic))
  have h : a.coefficient=b.coefficient := IsFractionRing.injective O K p
  exact ⟨h,Int.cast_injective (a.residue.symm.trans ((congrArg HolomorphicGerm.origin h).trans b.residue))⟩
end Factor


end SharpPeriods.MarkedDisc
