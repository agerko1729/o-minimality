module

public import PeriodHodgeCoordinates

@[expose] public section

/-!
# A meromorphic function on the complex projective line has finitely many poles
-/

noncomputable section

open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.HodgeCurves

open Bornology

def Sphere (f : ℂ → ℂ) := (∀ x,MeromorphicAt f x) ∧ MeromorphicAt (fun z : ℂ => f z⁻¹) 0

theorem finite {f : ℂ → ℂ} (h : Sphere f) : {x | ¬AnalyticAt ℂ f x}.Finite := by
  have ht : Tendsto (fun z : ℂ => z⁻¹) (cobounded ℂ) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv₀_cobounded,?_⟩
    have hn : ∀ᶠ z : ℂ in cobounded ℂ,z ≠ 0 := isBounded_singleton
    exact hn.mono fun z hz => inv_ne_zero hz
  have hb : IsBounded {x | ¬AnalyticAt ℂ f x} := by
    filter_upwards [ht.eventually h.2.eventually_analyticAt,
      show ∀ᶠ z : ℂ in cobounded ℂ,z ≠ 0 from isBounded_singleton] with z ha hn
    have he := ha.comp (f := fun y : ℂ => y⁻¹) (analyticAt_id.inv hn)
    have hf : AnalyticAt ℂ f z := by simpa only [comp_def,inv_inv] using he
    exact not_not.mpr hf
  have hc : IsCompact {x | ¬AnalyticAt ℂ f x} :=
    Metric.isCompact_iff_isClosed_bounded.mpr ⟨(isOpen_analyticAt ℂ f).isClosed_compl,hb⟩
  refine hc.finite (isDiscrete_iff_nhdsNE.mpr fun z _ => Filter.empty_mem_iff_bot.mp ?_)
  exact Filter.mem_inf_principal.mpr ((h.1 z).eventually_analyticAt.mono fun _ ha hn => hn ha)

end SharpPeriods.HodgeCurves
