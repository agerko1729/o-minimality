module

public import Speissegger.LocalCycles.View

@[expose] public section

/-! # Transporting a prescribed trace in physical time on the sphere -/

noncomputable section
open Set DulacOmin
namespace Speissegger.LocalCycles
open Question
open Sphere (visible paint read paint_visible chartField read_paint paint_read Tangent)
open SphereCycles (paint_injective)

set_option autoImplicit false

variable {n : Space} {X : Space → Space}

theorem painted_passage (hn : n ∈ sphere) (ht : Tangent X) (S : Set Plane) (H : Set Space) (x y : Plane) :
    passage X sphere (visible n) (paint n) S H x y ↔ stays (chartField n X) S (paint n ⁻¹' H) x y := by
  constructor
  · rintro ⟨T,η,⟨hT,hd,hr,hi,hg⟩,h₀,h₁,hh⟩
    have hv : MapsTo η (Icc 0 T) (visible n) := by
      rintro t ⟨hl,hu⟩
      rcases hl.eq_or_lt with rfl | hl
      · rw [h₀]; exact paint_visible hn _
      rcases hu.eq_or_lt with rfl | hu
      · rw [h₁]; exact paint_visible hn _
      exact (hi t ⟨hl,hu⟩).1
    have hseg : Sphere.Segment X (visible n \ (paint n '' S)) η 0 T := ⟨hT,hd,hr,hi,hg⟩
    have hp : Sphere.pole n ∉ η '' Icc 0 T := by rintro ⟨t,he,hp⟩; exact (hv he).2 hp
    have h := Sphere.read_segment hn ht hseg hp
    have hx : paint n x ∈ H := h₀ ▸ hh (left_mem_Icc.mpr hT.le)
    have hy : paint n y ∈ H := h₁ ▸ hh (right_mem_Icc.mpr hT.le)
    refine ⟨hx,hy,T,_,⟨hT,h.deriv,h.regular,?_⟩,
      (congrArg _ h₀).trans (read_paint hn x),(congrArg _ h₁).trans (read_paint hn y)⟩
    intro t he
    have he' := Ioo_subset_Icc_self he
    change paint n (read n (η t)) ∈ H ∧ read n (η t) ∉ S
    rw [paint_read hn (hv he')]
    exact ⟨hh he',fun h' => (hi t he).2 ⟨_,h',paint_read hn (hv he')⟩⟩
  rintro ⟨hx,hy,T,η,h,h₀,h₁⟩
  have hi : DulacOmin.Returns.Segment (chartField n X) (paint n ⁻¹' (visible n \ (paint n '' S))) η 0 T := by
    refine ⟨h.lt,h.deriv,h.regular,fun t he => ⟨paint_visible hn _,?_⟩⟩
    rintro ⟨z,hz,hp⟩
    exact (h.inside t he).2 (paint_injective hn hp ▸ hz)
  have hs := Sphere.paint_segment hn ht hi
  have hh := Recovery.segment_maps h (h₀.symm ▸ hx) (h₁.symm ▸ hy) sdiff_subset
  exact ⟨T,_,⟨hs.lt,hs.deriv,hs.regular,hs.inside,hs.surface⟩,congrArg _ h₀,congrArg _ h₁,hh⟩

theorem painted_orbits (hn : n ∈ sphere) (ht : Tangent X) :
    Carries (paint n) (visible n) (Dulac.IsPeriodicOrbit (chartField n X)) (CycleQuestion.Orbit sphere X) := by
  refine ⟨fun _ h => SphereCycles.paint_orbit ht hn h,fun C h hs => ?_⟩
  have hp : Sphere.pole n ∉ C := fun hp => (hs hp).2 rfl
  exact ⟨read n '' C,(CycleQuestion.sphere_orbit.mp h).read hn hp,SphereCycles.image_read hn hs⟩

theorem painted_cycles (hn : n ∈ sphere) (ht : Tangent X) :
    Carries (paint n) (visible n) (Dulac.IsLimitCycle (chartField n X)) (CycleQuestion.LimitCycle sphere X) := by
  refine ⟨fun _ h => SphereCycles.paint_limit ht hn h,fun C h hs => ?_⟩
  have hp : Sphere.pole n ∉ C := fun hp => (hs hp).2 rfl
  exact ⟨read n '' C,(CycleQuestion.sphere_limit.mp h).read ht hn hp,SphereCycles.image_read hn hs⟩

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] {V : A × Space → Space}

theorem sphere_view (h : SphereCycles.System V univ) (hn : n ∈ sphere) :
    View V sphere (sphere \ {pole n}) (fromChart n) (fun a => chartVelocity n (fun z => V (a,z))) := by
  have he : (fun a => chartVelocity n (fun z => V (a,z))) =
      (fun a => chartField n (SphereCycles.field V a)) := funext fun _ => chartVelocity_eq hn _
  rw [he]
  have hg : Cycles.Global (fun w : A × Plane => chartField n (SphereCycles.field V w.1) w.2) := by
    have hp := h.charts.pullback ((DefMap.var (X := A)).pair (DefMap.const n))
    convert hp using 1
    funext ⟨a,z⟩
    exact (congrFun (SphereCycles.System.eq (V := V) (mem_univ a) hn) z).symm
  have ht := fun a => h.tangent a (mem_univ _)
  exact ⟨hg,Sphere.paint_definable (DefMap.const n) DefMap.var,SphereCycles.paint_continuous n,
    paint_injective hn,sdiff_subset,paint_visible hn,fun a => painted_passage hn (ht a),
    fun a => painted_orbits hn (ht a),fun a => painted_cycles hn (ht a)⟩

end Speissegger.LocalCycles
