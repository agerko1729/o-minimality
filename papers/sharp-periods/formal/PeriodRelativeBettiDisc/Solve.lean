module

public import PeriodAlteration.Implicit

@[expose] public section

/-!
# An analytic inverse for a family specializing to the identity
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.DiscMonodromy

open scoped BigOperators

open Alteration Function Set Filter
open scoped Topology ContDiff

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {g : ℂ × V → V}

theorem solve (ha : AnalyticAt ℂ g 0) (hv : ∀ v, g (0,v) = v)
    (hz : ∀ᶠ z in 𝓝 (0:ℂ), g (z,0) = 0) :
    ∃ u : ℂ × V → V, AnalyticAt ℂ u 0 ∧ u 0 = 0 ∧
      (∀ᶠ z in 𝓝 (0:ℂ), u (z,0) = 0) ∧ ∀ᶠ x in 𝓝 0, g (x.1,u x) = x.2 := by
  let _ := FiniteDimensional.complete ℂ V
  let p : (ℂ × V) × V → V := fun t => g (t.1.1,t.2)-t.1.2
  have hr : AnalyticAt ℂ (fun t : (ℂ × V) × V => (t.1.1,t.2)) 0 :=
    (analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd
  have hp : AnalyticAt ℂ p 0 := (ha.comp (f := fun t : (ℂ × V) × V => (t.1.1,t.2)) hr).sub
    (analyticAt_snd.comp analyticAt_fst)
  have h₀ : p 0 = 0 := sub_eq_zero.mpr (hv _)
  let l := ContinuousLinearMap.inr ℂ (ℂ × V) V
  have he : (fun v => p (l v)) = id := by funext v; exact (sub_zero _).trans (hv v)
  have hn : Nonsingular p 0 := by
    intro v hh
    have h := D_comp (g := p) (f := l) (x := 0) hp (l.analyticAt 0) v
    rw [he,D_id,D_linear] at h
    exact h.trans hh
  have hf : ContDiffAt ℂ ω p 0 := hp.contDiffAt
  have ho : (ω : ℕ∞ω) ≠ 0 := by simp
  let u := hf.implicitFunction ho hn.invertible
  refine ⟨u,(hf.contDiffAt_implicitFunction ho hn.invertible).analyticAt,
    hf.implicitFunction_apply_self ho hn.invertible,?_,?_⟩
  · have ht : Tendsto (fun z : ℂ => ((z,(0:V)),(0:V))) (𝓝 0) (𝓝 0) :=
      (continuousAt_id.prodMk continuousAt_const).prodMk continuousAt_const
    filter_upwards [hz,ht.eventually (hf.eventually_apply_eq_iff_implicitFunction ho hn.invertible)] with z h₁ h₂
    exact h₂.mp ((sub_eq_zero.mpr h₁).trans h₀.symm)
  filter_upwards [hf.eventually_apply_implicitFunction ho hn.invertible] with x hx
  exact sub_eq_zero.mp (hx.trans h₀)

end SharpPeriods.RelativeBetti.DiscMonodromy
