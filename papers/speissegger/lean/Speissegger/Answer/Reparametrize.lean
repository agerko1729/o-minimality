module

public import Speissegger.Answer.InverseClock
public import Speissegger.QuestionSigns
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Reparametrizing an oriented regular leaf by physical time -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Question
set_option autoImplicit false


variable {a b : Option ℝ} {X : Space → Space} {H : Set Space} {γ : ℝ → Space} {x y : Space}

theorem oriented.passage (h : oriented X H (times a b) γ) (hi : (times a b).Nonempty)
    (hs : H ⊆ sphere) (hx : x ∈ sphere) (hy : y ∈ sphere) (hx' : X x ≠ 0) (hy' : X y ≠ 0)
    (hl : Tendsto γ (leftEnd a) (𝓝 x)) (hr : Tendsto γ (rightEnd b) (𝓝 y)) :
    passage X H x y := by
  obtain ⟨s,hc,he⟩ := h
  let φ := fun t : ℝ => ∫ u in hi.choose..t, s u
  have hd (t) (ht : t ∈ times a b) : HasDerivAt φ (s t) t := by
    have ho := times_open a b
    have hv := (times_ordered a b).uIcc_subset hi.choose_spec ht
    exact intervalIntegral.integral_hasDerivAt_right (hc.mono hv).intervalIntegrable
      (hc.stronglyMeasurableAtFilter ho t ht) (hc.continuousAt (ho.mem_nhds ht))
  obtain ⟨c,d,ψ,hj,hm,hder,hleft,hright⟩ := inverse_clock hi (fun t ht => (he t ht).1) hd
  refine ⟨hx,hy,hx',hy',c,d,γ ∘ ψ,hj,?_,hl.comp hleft,hr.comp hright⟩
  intro t ht
  obtain ⟨hpos,hγ,hn,hH⟩ := he (ψ t) (hm ht)
  refine ⟨?_,hn,hH,hs hH⟩
  simpa only [Function.comp_apply,smul_smul,inv_mul_cancel₀ hpos.ne',one_smul] using
    hγ.scomp t (hder t ht)

end Speissegger.Question
