module

public import Speissegger.Recovery.SphereSegment
public import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Choosing a pole outside a spherical trajectory

In any stereographic chart the visible portion of a differentiable
trajectory has planar measure zero. Parametrize it by a planar map
on the null set consisting of the visible times on the horizontal axis.
-/

@[expose] public section
noncomputable section

open Set Filter Function Topology Dulac MeasureTheory
namespace Speissegger.Sphere

lemma planar_curve_null {f : ℝ → Plane} {s : Set ℝ}
    (hf : ∀ t ∈ s, DifferentiableAt ℝ f t) : volume (f '' s) = 0 := by
  let g : Plane → Plane := fun z => f z.1
  let T := s ×ˢ ({0} : Set ℝ)
  have hd : DifferentiableOn ℝ g T :=
    fun z hz => ((hf z.1 hz.1).comp z differentiableAt_fst).differentiableWithinAt
  have hn : volume T = 0 := by
    change (volume.prod volume) (s ×ˢ ({0} : Set ℝ)) = 0
    simp [Measure.prod_prod]
  have he : f '' s = g '' T := by
    ext z
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨(t,0),⟨ht,rfl⟩,rfl⟩
    rintro ⟨p,hp,rfl⟩
    exact ⟨p.1,hp.1,rfl⟩
  rw [he]
  exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hd hn

lemma exists_visible {p : Space} (hp : p ∈ globe) : ∃ n ∈ globe, p ∈ visible n := by
  obtain ⟨q,hq,hn⟩ : ∃ q ∈ globe, p ≠ q := by
    by_cases he : p = north
    · exact ⟨((0,0),-1),by simp [globe,dot],by simp [he,north]; norm_num⟩
    exact ⟨north,north_mem,he⟩
  obtain ⟨n,hn',he⟩ := exists_frame hq
  exact ⟨n,hn',hp,by simpa [he] using hn⟩

theorem Segment.misses {X : Space → Space} {H W : Set Space} {γ : ℝ → Space} {s t : ℝ}
    (h : Segment X H γ s t) (hw : IsClosed W) (hp : ¬globe ⊆ W) :
    ∃ p ∈ globe, p ∉ W ∧ p ∉ γ '' Icc s t := by
  obtain ⟨p,hp,hp'⟩ := Set.not_subset.mp hp
  obtain ⟨n,hn,hv⟩ := exists_visible hp
  let S := Icc s t ∩ γ ⁻¹' visible n
  let f := fun u => read n (γ u)
  have hf : volume (f '' S) = 0 :=
    planar_curve_null fun u hu => (read_deriv hn (h.deriv u hu.1) hu.2).differentiableAt
  let O := paint n ⁻¹' Wᶜ
  have ho : IsOpen O := hw.isOpen_compl.preimage <| continuous_iff_continuousAt.mpr fun _ =>
    (analytic_reflect analyticAt_const (analytic_embed analyticAt_id)).continuousAt
  have hne : O.Nonempty := ⟨read n p,by change paint n (read n p) ∉ W; rwa [paint_read hn hv]⟩
  have hsub : ¬O ⊆ f '' S := fun hs => (ho.measure_pos volume hne).ne' (measure_mono_null hs hf)
  obtain ⟨z,hz,hz'⟩ := Set.not_subset.mp hsub
  refine ⟨paint n z,(paint_visible hn z).1,hz,?_⟩
  rintro ⟨u,hu,he⟩
  apply hz'
  exact ⟨u,⟨hu,by change γ u ∈ visible n; rw [he]; exact paint_visible hn z⟩,
    by change read n (γ u) = z; rw [he,read_paint hn]⟩

theorem exposed_of_closed {X : Space → Space} {W H : Set Space} (hw : IsClosed W) (hp : ¬globe ⊆ W) :
    Exposed X W H := fun _ _ h _ _ => h.misses hw hp

end Speissegger.Sphere
