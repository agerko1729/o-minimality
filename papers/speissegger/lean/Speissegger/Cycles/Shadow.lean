module

public import Speissegger.Cycles.Event
public import Speissegger.Cycles.Circuit
public import Dulac.Dynamics.Transitions

@[expose] public section

/-!
# Continuing a transverse intersection along one regular orbit

The initial point ranges over the plane. The argument uses the
analytic flow along the given time interval and an implicit event
time, following Dulac.analytic_passage.
-/

noncomputable section
open Set Filter Topology Dulac DulacOmin.Returns
namespace Speissegger.Cycles

set_option autoImplicit false

variable {X : Plane → Plane} {O S C U W : Set Plane} {x y : Plane}

/-- The endpoint remains near the prescribed crossing and the
whole connecting arc remains in the prescribed neighborhood. -/
theorem shadow (ha : AnalyticOnNhd ℝ X O) (hS : Section X S) (hy : y ∈ S)
    (hU : IsOpen U) (hW : W ∈ 𝓝 y) (hr : Surface.Runs X (U ∩ O) x y) :
    ∀ᶠ z in 𝓝 x, ∀ D, IsPeriodicOrbit X D → D ⊆ O → z ∈ D →
      ∃ p ∈ D ∩ S, p ∈ W ∧ Surface.Runs X (U ∩ O) z p := by
  obtain ⟨T,γ,hT,h₀,h₁,hγ⟩ := hr
  let F := fun p : ℝ × Plane => X p.2
  have hA (z : Plane) (hz : z ∈ O) : AnalyticAt ℝ F (0,z) := (ha z hz).comp_of_eq analyticAt_snd rfl
  have hsol (t) (ht : t ∈ Icc 0 T) : GermFlow.Solution F 0 γ t :=
    ⟨(hγ t ht).1,hA _ (hγ _ ht).2.2⟩
  obtain ⟨f,V,hV,δ,hδ,href,hf⟩ := GermFlow.analytic_along (0:ℝ) hT.le hsol
  rw [h₀] at hV href
  let ψ := fun p : Plane × ℝ => f ((0,p.1),p.2)
  have hnear : ∀ᶠ z in 𝓝 x, ((0:ℝ),z) ∈ V := (continuousAt_const.prodMk continuousAt_id) hV
  have hall : ∀ᶠ z in 𝓝 x, ψ (z,0) = z ∧ ∀ t ∈ Ioo (-δ) (T+δ),
      AnalyticAt ℝ ψ (z,t) ∧ GermFlow.Solution F 0 (fun s => ψ (z,s)) t := by
    filter_upwards [hnear] with z hz
    refine ⟨(hf _ hz).1,fun t ht => ?_⟩
    obtain ⟨han,hsol⟩ := (hf _ hz).2 t ht
    exact ⟨han.comp_of_eq ((analyticAt_const.prod analyticAt_fst).prod analyticAt_snd) rfl,hsol⟩
  obtain ⟨g,hg,htr,hout⟩ := hS.event hy
  have hfinal : ψ (x,T) = y := (href T (right_mem_Icc.mpr hT.le)).trans h₁
  obtain ⟨han,hsol⟩ := hall.self_of_nhds.2 T ⟨by linarith,by linarith⟩
  have hder : deriv (fun t => g (ψ (x,t))) T ≠ 0 := by
    rw [← hfinal] at hg htr
    rw [show deriv (fun s => g (ψ (x,s))) T = _ from
      (hg.differentiableAt.hasFDerivAt.comp_hasDerivAt T hsol.1).deriv]
    exact htr
  obtain ⟨τ,he,hτ,hg',_⟩ := analytic_event (hg.comp_of_eq han hfinal) hder
  let p := fun z => ψ (z,τ z)
  have ht : ∀ᶠ z in 𝓝 x, τ z ∈ Ioo 0 (T+δ) :=
    hτ.continuousAt (isOpen_Ioo.mem_nhds (he.symm ▸ ⟨hT,by linarith⟩))
  have he' : p x = y := by simp only [p,he,hfinal]
  have hp : Tendsto p (𝓝 x) (𝓝 y) := by
    rw [← he']
    exact han.continuousAt.comp_of_eq (continuousAt_id.prodMk hτ.continuousAt) (by simp [he])
  have hu : ∀ᶠ z in 𝓝 x, ∀ b ∈ Icc (0:ℝ) 1, ψ (z,b*τ z) ∈ U := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro b hb
    have hmem : b*τ x ∈ Icc 0 T := by
      rw [he]
      exact ⟨mul_nonneg hb.1 hT.le,mul_le_of_le_one_left hT.le hb.2⟩
    have he'' : ψ (x,b*τ x) = γ (b*τ x) := href _ hmem
    have hm : ψ (x,b*τ x) ∈ U := he''.symm ▸ (hγ _ hmem).2.1
    have hc : ContinuousAt (fun w : Plane × ℝ => (w.1,w.2*τ w.1)) (x,b) :=
      continuousAt_fst.prodMk (continuousAt_snd.mul (hτ.continuousAt.comp continuousAt_fst))
    have hx := (hall.self_of_nhds.2 (b*τ x) ⟨by linarith [hmem.1],by linarith [hmem.2]⟩).1
    exact (hx.continuousAt.comp_of_eq hc rfl) (hU.mem_nhds hm)
  filter_upwards [hall,ht,hg',hp.eventually hout,hp hW,hu] with z hz ht he ho hp hu
  rintro D ⟨η,hd,_,_,heD⟩ hs hmem
  obtain ⟨u,hu'⟩ := heD.symm ▸ hmem
  have hi (q) (hq : q ∈ Icc 0 (τ z)) :=
    (hz.2 q ⟨(neg_neg_of_pos hδ).trans_le hq.1,hq.2.trans_lt ht.2⟩).2
  have hj (q) (_ : q ∈ Icc 0 (τ z)) : GermFlow.Solution F 0 (fun v => η (v+u)) q :=
    ⟨solution_shift hd u q,hA _ (hs (heD ▸ mem_range_self _))⟩
  have hh := GermFlow.Solution.unique hi hj (by simpa only [zero_add] using hz.1.trans hu'.symm)
  have hD (q) (hq : q ∈ Icc 0 (τ z)) : ψ (z,q) ∈ D := by
    rw [show ψ (z,q) = η (q+u) from hh hq]
    exact heD ▸ mem_range_self _
  refine ⟨p z,⟨hD _ (right_mem_Icc.mpr ht.1.le),ho (he.trans (congrArg g hfinal))⟩,hp,
    τ z,fun q => ψ (z,q),ht.1,hz.1,rfl,fun q hq => ⟨(hi q hq).1,?_,hs (hD q hq)⟩⟩
  have hm : q/τ z ∈ Icc 0 1 := ⟨div_nonneg hq.1 ht.1.le,(div_le_one ht.1).mpr hq.2⟩
  simpa only [div_mul_cancel₀ _ ht.1.ne'] using hu _ hm

theorem follows (hr : Represents X O) (hC : IsPeriodicOrbit X C) (hs : C ⊆ O) (hx : x ∈ C)
    (hy : y ∈ C) (hU : C ⊆ U) : Surface.Runs X (U ∩ O) x y := by
  obtain ⟨T,η,h,he⟩ := hr C hC hs x hx
  have hh : ∃ q ∈ Ioc 0 T, η q = y := by
    obtain ⟨q,hq,he'⟩ := he.symm ▸ hy
    rcases hq.1.eq_or_lt with rfl | hl
    · exact ⟨T,⟨h.seg.lt,le_rfl⟩,h.stop.trans (h.start.symm.trans he')⟩
    exact ⟨q,⟨hl,hq.2⟩,he'⟩
  obtain ⟨q,hq,hy⟩ := hh
  refine ⟨q,η,hq.1,h.start,hy,fun t ht => ?_⟩
  have ht' := Icc_subset_Icc_right hq.2 ht
  exact ⟨h.seg.deriv _ ht',hU (he ▸ mem_image_of_mem _ ht'),h.maps ht'⟩

end Speissegger.Cycles
