module

public import Speissegger.COne.Unique
public import DulacOmin.TangentBoxes
public import Hilbert16.Assembly.Link

@[expose] public section

/-!
# Comparing flow germs at one marked section

Analyticity of the field at the point on the section
suffices for agreement on a short two-sided time buffer.
-/

noncomputable section
open Set Filter Topology Function Dulac Hilbert16 Hilbert16.Holonomy

namespace Speissegger.COne

set_option autoImplicit false

variable {V : Plane → Plane} {x y : Plane} {T : ℝ}

theorem germ_agreement {f g : Plane → Plane}
    (hf : ∀ᶠ q in 𝓝 (0:Plane), Solution V (fun t => f (q.1,t)) q.2)
    (hg : ∀ᶠ q in 𝓝 (0:Plane), Solution V (fun t => g (q.1,t)) q.2)
    (he : ∀ᶠ r in 𝓝 (0:ℝ), f (r,0) = g (r,0)) : f =ᶠ[𝓝 (0:Plane)] g := by
  obtain ⟨U,hU,W,hW,h⟩ := mem_nhds_prod_iff.mp (hf.and hg)
  obtain ⟨l,r,hlr,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hW
  filter_upwards [prod_mem_nhds (inter_mem hU he) (isOpen_Ioo.mem_nhds hlr)] with q hq
  have hp (t) (ht : t ∈ Ioo l r) := h (show (q.1,t) ∈ U ×ˢ W from ⟨hq.1.1,hsub ht⟩)
  exact Solution.uniqueOn (X := V) (f := fun t => f (q.1,t)) (g := fun t => g (q.1,t))
    ordConnected_Ioo (fun t ht => (hp t ht).1)
    (fun t ht => (hp t ht).2) hlr hq.1.2 hq.2

theorem agreeAt (A : Arc V x T) (B : Box V y) (ha : AnalyticAt ℝ V y)
    {H τ : ℝ → ℝ} (hH : ContinuousAt H 0) (hτ : ContinuousAt τ 0)
    (he : H 0 = 0) (ht : τ 0 ∈ Icc 0 T)
    (h : ∀ᶠ r in 𝓝 (0:ℝ), A.flow (r,τ r) = sectionAt V y (H r)) :
    ∀ᶠ q in 𝓝 (0:Plane), A.flow (q.1,q.2 + τ q.1) = B.flow (H q.1,q.2) := by
  let u := fun q : Plane => (q.1,q.2+τ q.1)
  let v := fun q : Plane => (H q.1,q.2)
  have hu : Tendsto u (𝓝 0) (𝓝 (0,τ 0)) := by
    have hc : ContinuousAt u 0 := continuousAt_fst.prodMk
      (continuousAt_snd.add (hτ.comp_of_eq continuousAt_fst rfl))
    simpa [u] using hc.tendsto
  have hv : Tendsto v (𝓝 0) (𝓝 (0:Plane)) := by
    have hc : ContinuousAt v 0 := (hH.comp_of_eq continuousAt_fst rfl).prodMk continuousAt_snd
    simpa [v,he,show ((0,0):Plane) = 0 from rfl] using hc.tendsto
  have hA : A.flow (0,τ 0) = y := by simpa [he] using h.self_of_nhds
  have ha' : ∀ᶠ q in 𝓝 (0:Plane), AnalyticAt ℝ V (A.flow (u q)) := by
    have hlim := (A.analytic ht).continuousAt.tendsto.comp hu
    rw [hA] at hlim
    exact hlim.eventually ha.eventually_analyticAt
  have hb' : ∀ᶠ q in 𝓝 (0:Plane), AnalyticAt ℝ V (B.flow (v q)) := by
    have hlim : Tendsto (B.flow ∘ v) (𝓝 (0:Plane)) (𝓝 (B.flow 0)) :=
      (B.toArc.analytic ⟨le_rfl,le_rfl⟩).continuousAt.tendsto.comp hv
    rw [B.toArc.base] at hlim
    exact hlim.eventually ha.eventually_analyticAt
  have hsol : ∀ᶠ q in 𝓝 (0:Plane), Solution V (fun t => (A.flow ∘ u) (q.1,t)) q.2 := by
    filter_upwards [ha',hu.eventually (prod_mem_nhds A.run (isOpen_Ioo.mem_nhds (A.interval ht)))] with q hreg hm
    exact ⟨(hm.1.2 _ hm.2).2.comp_add_const q.2 (τ q.1),hreg.contDiffAt⟩
  have hsol' : ∀ᶠ q in 𝓝 (0:Plane), Solution V (fun t => (B.flow ∘ v) (q.1,t)) q.2 := by
    have hi := B.toArc.interval (show (0:ℝ) ∈ Icc 0 0 from ⟨le_rfl,le_rfl⟩)
    filter_upwards [hb',hv.eventually (prod_mem_nhds B.toArc.run (isOpen_Ioo.mem_nhds hi))] with q hreg hm
    exact ⟨(hm.1.2 _ hm.2).2,hreg.contDiffAt⟩
  apply germ_agreement hsol hsol'
  have hlim : Tendsto H (𝓝 0) (𝓝 0) := by simpa only [he] using hH.tendsto
  filter_upwards [h,hlim.eventually B.toArc.run] with r hr hr'
  simpa only [comp_apply,u,v,zero_add] using hr.trans hr'.1.symm

end Speissegger.COne
