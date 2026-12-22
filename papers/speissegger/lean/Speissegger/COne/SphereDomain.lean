module

public import Speissegger.COne.Cutoff
public import Speissegger.Recovery.SphereSegment

@[expose] public section

/-!
# Intrinsic phase regularity on an open part of the sphere

All smoothness conditions use the phase fibre at a single
parameter and the usual stereographic coordinates. No
extension through the edge of the domain is required.
-/

noncomputable section
open Set Filter Topology Dulac Hilbert16 DulacOmin
open Speissegger.Sphere

namespace Speissegger.COne.Spherical

set_option autoImplicit false

variable {A : Type} {V : A × Space → Space} {D W H : Set (A × Space)} {n : Space}

structure RegularDomain (D : Set (A × Space)) (V : A × Space → Space) : Prop where
  openChart : ∀ a n, n ∈ globe → IsOpen (paint n ⁻¹' sliceAt D a)
  regularChart : ∀ a n, n ∈ globe → ContDiffOn ℝ 1 (fun z => V (a,paint n z)) (paint n ⁻¹' sliceAt D a)
  tangent : ∀ a x, x ∈ globe → (a,x) ∈ D → dot x (V (a,x)) = 0

theorem RegularDomain.chart (h : RegularDomain D V) (a : A) (hn : n ∈ globe)
    {z : Plane} (hz : (a,paint n z) ∈ D) :
    ContDiffAt ℝ 1 (chartField n (fun x => V (a,x))) z := by
  have hval := (h.regularChart a n hn).contDiffAt ((h.openChart a n hn).mem_nhds hz)
  have hr : AnalyticAt ℝ (reflect n) (V (a,paint n z)) := analytic_reflect analyticAt_const analyticAt_id
  have hv : AnalyticAt ℝ (fun w : Plane × Space => velocity w.1 w.2)
      (z,reflect n (V (a,paint n z))) := analytic_velocity analyticAt_fst analyticAt_snd
  exact hv.contDiffAt.comp z (contDiffAt_id.prodMk (hr.contDiffAt.comp z hval))

theorem RegularDomain.extended_tangent (h : RegularDomain D V) (a : A) :
    Tangent (fun x => D.indicator V (a,x)) := by
  intro x hx
  by_cases hi : (a,x) ∈ D
  · simpa [hi] using h.tangent a x hx hi
  simp [hi,dot]

theorem RegularDomain.extended (h : RegularDomain D V) (a : A) (hn : n ∈ globe) :
    Regular (chartField n (fun x => D.indicator V (a,x))) := by
  intro z hz
  have hm : (a,paint n z) ∈ D := by
    by_contra he
    exact hz (by simp [chartField,he,reflect,dot,velocity])
  have he : chartField n (fun x => D.indicator V (a,x)) =ᶠ[𝓝 z] chartField n (fun x => V (a,x)) := by
    filter_upwards [(h.openChart a n hn).eventually_mem hm] with y hy
    change (a,paint n y) ∈ D at hy
    simp only [chartField,indicator_of_mem hy]
  exact (h.chart a hn hm).congr_of_eventuallyEq he

theorem on_domain {a : A} {γ : ℝ → Space} {t : ℝ} :
    Segment (fun z => D.indicator V (a,z)) (sliceAt H a) γ 0 t ↔
    (a,γ 0) ∈ D ∧ (a,γ t) ∈ D ∧ Segment (fun z => V (a,z)) (sliceAt (H ∩ D) a) γ 0 t := by
  constructor
  · intro h
    have hm (s) (hs : s ∈ Icc 0 t) : (a,γ s) ∈ D := by
      by_contra he
      exact h.regular s hs (indicator_of_notMem he V)
    have he (s) (hs : s ∈ Icc 0 t) := indicator_of_mem (hm s hs) V
    exact ⟨hm _ (left_mem_Icc.mpr h.lt.le),hm _ (right_mem_Icc.mpr h.lt.le),h.lt,
      fun s hs => (h.deriv s hs).congr_deriv (he s hs),fun s hs => he s hs ▸ h.regular s hs,
      fun s hs => ⟨h.inside s hs,hm s (Ioo_subset_Icc_self hs)⟩,h.surface⟩
  rintro ⟨h₀,h₁,h⟩
  have hm (s) (hs : s ∈ Icc 0 t) : (a,γ s) ∈ D := by
    rcases hs.1.eq_or_lt with rfl | hl
    · exact h₀
    rcases hs.2.eq_or_lt with rfl | hr
    · exact h₁
    exact (h.inside s ⟨hl,hr⟩).2
  have he (s) (hs : s ∈ Icc 0 t) := indicator_of_mem (hm s hs) V
  exact ⟨h.lt,fun s hs => (h.deriv s hs).congr_deriv (he s hs).symm,
    fun s hs => (he s hs).symm ▸ h.regular s hs,fun s hs => (h.inside _ hs).1,h.surface⟩

theorem marks_domain : markedReturns (D.indicator V) W H = markedReturns V (W ∩ D) (H ∩ D) := by
  ext ⟨⟨a,x,y⟩,z⟩
  constructor
  · rintro ⟨hx,hy,t,γ,h,rfl,rfl,hz⟩
    obtain ⟨hdx,hdy,h'⟩ := on_domain.mp h
    exact ⟨⟨hx,hdx⟩,⟨hy,hdy⟩,t,γ,h',rfl,rfl,hz⟩
  rintro ⟨⟨hx,hdx⟩,⟨hy,hdy⟩,t,γ,h,rfl,rfl,hz⟩
  exact ⟨hx,hy,t,γ,on_domain.mpr ⟨hdx,hdy,h⟩,rfl,rfl,hz⟩

end Speissegger.COne.Spherical
