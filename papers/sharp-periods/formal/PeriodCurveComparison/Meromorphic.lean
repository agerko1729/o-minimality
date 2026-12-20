module

public import PeriodCurveComparison.Omission
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Meromorphic.Basic

@[expose] public section

/-!
# Meromorphic extension across the missing finite points and infinity
-/

noncomputable section

open Set Filter Function
open scoped Classical Topology Matrix

namespace SharpPeriods.CurveComparison

variable {s : Finset ℂ} {f : ℂ → ℂ}

theorem meromorphic (ha : AnalyticOnNhd ℂ f (line s)) (hf : ∀ c, (fiber s f c).Finite) (x : ℂ) :
    MeromorphicAt f x := by
  obtain ⟨c,a,hp,h⟩ := omission ha hf x
  let g := fun z => (f z - c)⁻¹
  have hd : ∀ᶠ z in 𝓝[≠] x, DifferentiableAt ℂ g z := by
    filter_upwards [h, eventually_line s x] with z hz ht
    exact ((ha z ht).differentiableAt.sub_const c).inv (norm_pos_iff.mp (lt_of_lt_of_le hp hz))
  have hb : IsBoundedUnder (· ≤ ·) (𝓝[≠] x) (fun z => ‖g z - g x‖) := by
    refine ⟨a⁻¹ + ‖g x‖, h.mono fun z hz => (norm_sub_le _ _).trans ?_⟩
    exact add_le_add_left (by simpa [g] using (inv_le_inv₀ (lt_of_lt_of_le hp hz) hp).mpr hz) _
  let k := update g x ((𝓝[≠] x).limUnder g)
  have hc : ContinuousAt k x := continuousAt_update_same.mpr
    (Complex.tendsto_limUnder_of_differentiable_on_punctured_nhds_of_bounded_under hd hb)
  have hk : AnalyticAt ℂ k x := by
    apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt _ hc
    filter_upwards [hd, self_mem_nhdsWithin] with z hz ht
    exact hz.congr_of_eventuallyEq ((eventually_ne_nhds ht).mono fun t h => update_of_ne h _ _)
  apply (hk.meromorphicAt.inv.add (analyticAt_const (v := c)).meromorphicAt).congr
  filter_upwards [self_mem_nhdsWithin] with z hz
  simp [k,g,update_of_ne (show z ≠ x from hz)]

theorem infinity (ha : AnalyticOnNhd ℂ f (line s)) (hf : ∀ c, (fiber s f c).Finite) :
    MeromorphicAt (fun z : ℂ => f z⁻¹) 0 := by
  let t := insert 0 (s.image Inv.inv)
  have hm (z) (hz : z ∈ line t) : z ≠ 0 ∧ z⁻¹ ∈ line s :=
    ⟨fun he => hz (he ▸ Finset.mem_insert_self ..), fun he =>
      hz (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,he,inv_inv _⟩))⟩
  apply meromorphic (s := t)
  · exact fun z hz => (ha _ (hm z hz).2).comp (analyticAt_id.inv (hm z hz).1)
  · exact fun c => (hf c).of_injOn (f := Inv.inv) (fun z hz => show z⁻¹ ∈ fiber s f c from ⟨(hm z hz.1).2,hz.2⟩)
      inv_injective.injOn

end SharpPeriods.CurveComparison
