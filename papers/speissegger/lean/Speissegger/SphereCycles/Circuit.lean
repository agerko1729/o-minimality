module

public import Speissegger.SphereCycles.Charts

@[expose] public section

/-! # One full period in physical spherical time -/

noncomputable section
open Set Dulac
namespace Speissegger.SphereCycles
open Sphere

set_option autoImplicit false

variable {X : Space → Space} {η : ℝ → Space} {ζ : ℝ → Plane} {n x : Space} {z : Plane} {T : ℝ}

structure Circuit (X : Space → Space) (x : Space) (η : ℝ → Space) (T : ℝ) : Prop where
  seg : Segment X ({x}ᶜ) η 0 T
  start : η 0 = x
  stop : η T = x

theorem Circuit.orbit (h : Circuit X x η T) : Orbit X (η '' Icc 0 T) := by
  refine ⟨?_,h.seg.surface.image_subset⟩
  have he := h.stop.trans h.start.symm
  have hi : η '' Icc 0 T = η '' Ico 0 T := by
    refine Subset.antisymm ?_ (image_mono Ico_subset_Icc_self)
    rintro _ ⟨s,hs,rfl⟩
    rcases hs.2.eq_or_lt with rfl | hl
    · exact ⟨0,left_mem_Ico.mpr h.seg.lt,he.symm⟩
    exact ⟨s,⟨hs.1,hl⟩,rfl⟩
  rw [hi]
  exact periodicOrbit_of_closed h.seg.lt he h.seg.deriv (h.seg.regular _ (left_mem_Icc.mpr h.seg.lt.le))

theorem Circuit.read (h : Circuit X x η T) (ht : Tangent X) (hn : n ∈ globe) (hp : pole n ∉ η '' Icc 0 T) :
    Cycles.Circuit (chartField n X) univ (Sphere.read n x) (Sphere.read n ∘ η) T := by
  have hs := read_segment hn ht h.seg hp
  have hv := segment_visible h.seg hp
  have hx : x ∈ visible n := h.start ▸ hv (left_mem_Icc.mpr h.seg.lt.le)
  refine ⟨⟨hs.lt,hs.deriv,hs.regular,fun t hh => ⟨mem_univ _,?_⟩⟩,
    mem_univ _,congrArg _ h.start,congrArg _ h.stop⟩
  intro he
  have he' : Sphere.read n (η t) = Sphere.read n x := he
  exact hs.inside _ hh ((congrArg (paint n) he').trans (paint_read hn hx))

theorem paint_circuit (ht : Tangent X) (hn : n ∈ globe)
    (h : Cycles.Circuit (chartField n X) univ z ζ T) : Circuit X (paint n z) (paint n ∘ ζ) T := by
  have hs : DulacOmin.Returns.Segment (chartField n X) (paint n ⁻¹' {paint n z}ᶜ) ζ 0 T :=
    ⟨h.seg.lt,h.seg.deriv,h.seg.regular,fun t ht he => (h.seg.inside t ht).2 (paint_injective hn he)⟩
  exact ⟨paint_segment hn ht hs,congrArg _ h.start,congrArg _ h.stop⟩

theorem Orbit.circuit {C : Set Space} (h : Orbit X C) (ht : Tangent X)
    (hr : ∀ n ∈ globe, ContDiff ℝ 1 (chartField n X)) (hx : x ∈ C) :
    ∃ T η, Circuit X x η T ∧ η '' Icc 0 T = C := by
  obtain ⟨n,hn,hp⟩ := h.thin.miss
  obtain ⟨T,ζ,hz,he⟩ := Cycles.represents_global (hr n hn) _ (h.read hn hp) (subset_univ _)
    _ (mem_image_of_mem (Sphere.read n) hx)
  refine ⟨T,paint n ∘ ζ,?_,?_⟩
  · have hh := paint_circuit ht hn hz
    rwa [paint_read hn (h.visible hp hx)] at hh
  rw [image_comp,he,image_read hn (h.visible hp)]

end Speissegger.SphereCycles
