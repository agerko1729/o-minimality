module

public import Speissegger.Recovery.Crossings
public import Speissegger.Recovery.Model
public import Speissegger.Recovery.SegmentChange
public import Speissegger.ItineraryVisit

@[expose] public section

/-!
# Uniform depth in a compact analytic chart

A single bound covers all connected-section passages and all their
positive subsegments, even with different restrictions on the
subsegment interiors. The section may depend on the parameters.
Only the section and the actual full segment must lie in the square.
This depth result requires no assumption about scalar coverage.
-/

noncomputable section
open Set Dulac Hilbert16 Hilbert16.Interior.Bridge DulacOmin DulacOmin.Returns

namespace Speissegger.Recovery

set_option autoImplicit false

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {V : A × Plane → Plane} {L : Set Atom} {W : Set (A × Plane)} {B : Set A}

theorem global_subsegment_depth (hb : PlanarBound L)
    (ha : ∀ a, AnalyticOnNhd ℝ (fun z => V (a,z)) univ) (hv : DefMap L univ V)
    (hw : Definable L W) :
    ∃ n, ∀ (a : A) (D H : Set Plane) (γ : ℝ → Plane) (u v s t : ℝ),
      let X := fun p => V (a,p)
      let S := sliceAt W a
      IsPreconnected S → Disjoint D S → Segment X D γ u v → γ u ∈ S → γ v ∈ S →
      u ≤ s → t ≤ v → Disjoint H S → Segment X H γ s t → Chain X H n (γ s) (γ t) := by
  obtain ⟨n,hn⟩ := depth_of_crossings hb ha hv hw
  refine ⟨n,fun a D H γ u v s t hc hd h hu hv' hus htv hH hseg => ?_⟩
  let X := fun p => V (a,p)
  let g := fun r => γ (r+u)
  let f := fun r => γ (r+s)
  have hX (z) : AnalyticAt ℝ X z := ha a z (mem_univ _)
  have hfull : Segment X D g 0 (v-u) := Itinerary.shift h
  have h₀ : g 0 ∈ sliceAt W a := by simpa [g] using hu
  have h₁ : g (v-u) ∈ sliceAt W a := by simpa [g] using hv'
  have htime {r} (hr : r ∈ Ioo 0 (t-s)) : r+s-u ∈ Ioo 0 (v-u) :=
    ⟨by linarith [hr.1],by linarith [hr.2]⟩
  have he (r) : g (r+s-u) = f r := by simp [g,f]
  have hi : InjOn f (Ioo 0 (t-s)) := by
    intro r hr q hq heq
    have hh := hfull.inj_open hX h₀ hd (htime hr) (htime hq)
      ((he r).trans (heq.trans (he q).symm))
    linarith
  have hcross (S : Set Plane) (htr : Geometry.TransversePiece X S) (hd' : Disjoint S (sliceAt W a)) :
      (f '' Ioo 0 (t-s) ∩ S).Subsingleton := by
    apply (hfull.single hX hc h₀ h₁ hd htr hd').anti
    rintro _ ⟨⟨r,hr,rfl⟩,hm⟩
    exact ⟨⟨r+s-u,htime hr,he r⟩,hm⟩
  have hk := hn a H hH f (t-s) (Itinerary.shift hseg) hi (fun S ht hd' _ => hcross S ht hd')
  simpa [f] using hk 0 (t-s) le_rfl (sub_pos.mpr hseg.lt) le_rfl

theorem analytic_subsegment_depth (hB : IsCompact B) (hb : Definable sourceAtoms B)
    (ha : AnalyticOnNhd ℝ V (B ×ˢ Metric.closedBall (0 : Plane) 1))
    (hw : Definable sourceAtoms W) :
    ∃ n, ∀ (a : A), a ∈ B → ∀ (D H : Set Plane) (γ : ℝ → Plane) (u v s t : ℝ),
      let X := fun p => V (a,p)
      let S := sliceAt W a
      IsPreconnected S → S ⊆ Metric.ball 0 1 → MapsTo γ (Icc u v) (Metric.ball 0 1) →
      Disjoint D S → Segment X D γ u v → γ u ∈ S → γ v ∈ S →
      u ≤ s → t ≤ v → Disjoint H S → Segment X H γ s t → Chain X H n (γ s) (γ t) := by
  obtain ⟨M⟩ := model_exists hB hb ha
  have hplanar : PlanarBound sourceAtoms := by
    intro X _ _ _ F hF
    exact family_bound source_tests hF
  obtain ⟨n,hn⟩ := global_subsegment_depth hplanar M.analytic M.known (domain_definable M.gt hw)
  refine ⟨n,fun a hab D H γ u v s t hc hsq hs hd h hu hv hus htv hH hsub => ?_⟩
  let X := fun z => V (a,z)
  let Y := fun z => M.G (a,z)
  let φ := direct M.R
  let f := fun q => inverse M.R (γ q)
  have he (z : Plane) : Y z = divided M.R z (X (φ z)) := M.eqn a hab z
  have hsf : MapsTo γ (Icc s t) (Metric.ball 0 1) := fun _ hq => hs (Icc_subset_Icc hus htv hq)
  have hfull : Segment Y (φ ⁻¹' D) f u v := pull_segment M.gt he h hs
  have hpiece : Segment Y (φ ⁻¹' H) f s t := pull_segment M.gt he hsub hsf
  have h₀ : f u ∈ φ ⁻¹' sliceAt W a := by
    change direct M.R (inverse M.R (γ u)) ∈ sliceAt W a
    rwa [direct_inverse M.gt (hsq hu)]
  have h₁ : f v ∈ φ ⁻¹' sliceAt W a := by
    change direct M.R (inverse M.R (γ v)) ∈ sliceAt W a
    rwa [direct_inverse M.gt (hsq hv)]
  have hk := hn a (φ ⁻¹' D) (φ ⁻¹' H) f u v s t (preconnected_pull M.gt hc hsq)
    (hd.preimage φ) hfull h₀ h₁ hus htv (hH.preimage φ) hpiece
  have hchain := project_chain M.gt he hk
  simpa only [f,direct_inverse M.gt (hsf (left_mem_Icc.mpr hsub.lt.le)),
    direct_inverse M.gt (hsf (right_mem_Icc.mpr hsub.lt.le))] using hchain

theorem segment_maps {X : Plane → Plane} {S H : Set Plane} {γ : ℝ → Plane} {s t : ℝ}
    (h : Segment X H γ s t) (hs : γ s ∈ S) (ht : γ t ∈ S) (hh : H ⊆ S) :
    MapsTo γ (Icc s t) S := by
  intro q hq
  rcases hq.1.eq_or_lt with rfl | h₁
  · exact hs
  rcases hq.2.eq_or_lt with rfl | h₂
  · exact ht
  exact hh (h.inside _ ⟨h₁,h₂⟩)

theorem analytic_depth (hB : IsCompact B) (hb : Definable sourceAtoms B)
    (ha : AnalyticOnNhd ℝ V (B ×ˢ Metric.closedBall (0 : Plane) 1))
    (hw : Definable sourceAtoms W) :
    ∃ n, ∀ (a : A), a ∈ B → ∀ (H : Set Plane) (γ : ℝ → Plane) (t : ℝ),
      let X := fun p => V (a,p)
      let S := sliceAt W a
      IsPreconnected S → S ⊆ Metric.ball 0 1 → MapsTo γ (Icc 0 t) (Metric.ball 0 1) →
      Disjoint H S → Segment X H γ 0 t → γ 0 ∈ S → γ t ∈ S → Bounded X H γ t n := by
  obtain ⟨n,hn⟩ := analytic_subsegment_depth hB hb ha hw
  exact ⟨n,fun a hab H γ t hc hs hsq hd h h₀ h₁ u v hu huv hv =>
    hn a hab H H γ 0 t u v hc hs hsq hd h h₀ h₁ hu hv hd (h.restrict hu huv hv)⟩

end Speissegger.Recovery
