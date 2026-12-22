module

public import Speissegger.Recovery.Edges
public import Hilbert16.Interior.KnownAnalytic

@[expose] public section

/-!
# Compact analytic families have presented direction graphs

The index only records fields with at least one nonzero horizontal
velocity in the square. Compact analytic evaluation is available on
any encoded inputs with range in the compact set.
-/

noncomputable section
open Set Filter Topology Dulac Hilbert16 Hilbert16.Interior Hilbert16.Projection

namespace Speissegger.Recovery

set_option autoImplicit false

variable {α X Y Z : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem compact_known_neighborhood {K : Set X} {f : X → Y}
    (hk : IsCompact K) (hf : AnalyticOnNhd ℝ f K) :
    ∃ W : Set X, K ⊆ W ∧ Known (fun _ : α => W) (fun _ => f) := by
  classical
  have localGraph (x : K) :
      ∃ U, IsOpen U ∧ (x : X) ∈ U ∧ Known (fun _ : α => U) (fun _ => f) := by
    obtain ⟨r,hr,hR⟩ := Metric.mem_nhds_iff.mp (hf _ x.property).eventually_analyticAt
    obtain ⟨c,hc,hs⟩ := Bridge.quad_radius (Metric.closedBall_mem_nhds (x : X) (half_pos hr))
    let b := fun y : X => c-Domain.quad (y-(x:X))
    have hb (y) : AnalyticAt ℝ b y :=
      analyticAt_const.sub ((Domain.analytic_quad _).comp (analyticAt_id.sub analyticAt_const))
    let U := {y | 0 < b y}
    have ho : IsOpen U := isOpen_lt continuous_const (continuous_iff_continuousAt.mpr
      fun y => (hb y).continuousAt)
    have hu : (x:X) ∈ U := by simp [U,b,Domain.quad,hc]
    let L := Metric.closedBall (x:X) (r/2)
    have hL : U ⊆ L := fun y hy => hs y (sub_pos.mp hy)
    have ha : AnalyticOnNhd ℝ f L := fun y hy =>
      hR (Metric.closedBall_subset_ball (half_lt_self hr) hy)
    refine ⟨U,ho,hu,Known.boundedGraph (fun _ : Unit => b) (fun _ => hb) ?_
      (isCompact_closedBall _ _) hL f ha⟩
    exact fun _ => ⟨fun h _ => h,fun h => h ()⟩
  choose U ho hu hdef using localGraph
  obtain ⟨s,hs⟩ := hk.elim_finite_subcover U ho
    (fun x hx => mem_iUnion_of_mem (⟨x,hx⟩ : K) (hu ⟨x,hx⟩))
  let W := ⋃ i ∈ s, U i
  refine ⟨W,hs,?_⟩
  have hg := Encoded.all (fun i : ↥s => hdef i.val)
  unfold Known
  convert hg using 1
  ext a z
  constructor
  · rintro ⟨h,he⟩
    obtain ⟨i,hi,hm⟩ := mem_iUnion₂.mp h
    exact mem_iUnion_of_mem (⟨i,hi⟩ : ↥s) ⟨hm,he⟩
  intro hz
  obtain ⟨i,hm,he⟩ := mem_iUnion.mp hz
  exact ⟨mem_iUnion₂.mpr ⟨i.val,i.property,hm⟩,he⟩

theorem compact_known {K : Set X} {f : X → Y} {s : α → Set Z} {g : α → Z → X}
    (hg : Known s g) (he : ∀ a z, z ∈ s a → g a z ∈ K)
    (hk : IsCompact K) (hf : AnalyticOnNhd ℝ f K) :
    Known s (fun a z => f (g a z)) := by
  obtain ⟨W,hW,h⟩ := compact_known_neighborhood (α := α) hk hf
  exact hg.compose h fun a z hz => hW (he a z hz)

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {B : Set A} {V : A × Plane → Plane}

def compactSystem (B : Set A) (V : A × Plane → Plane)
    (h : AnalyticOnNhd ℝ V (B ×ˢ Metric.closedBall (0 : Plane) 1)) : Scalar.System where
  Index := {a // a ∈ B ∧ ∃ z ∈ Metric.ball (0 : Plane) 1, (V (a,z)).1 ≠ 0}
  V a z := V (a.val,z)
  patches p U := by
    apply Scalar.Model.of_analytic
    have hx : ∀ᶠ x in U.tested, x.2 ∈ Metric.ball (0 : Plane) 1 :=
      ⟨Scene.Patch.whole U,fun _ hx => hx.1⟩
    filter_upwards [hx] with x hx
    exact (h ((p x.1).val,x.2) ⟨(p x.1).property.1,Metric.ball_subset_closedBall hx⟩).comp
      (analyticAt_const.prod analyticAt_id)

omit [FiniteDimensional ℝ A] in
theorem compact_fibre (h : AnalyticOnNhd ℝ V (B ×ˢ Metric.closedBall (0 : Plane) 1))
    (a : (compactSystem B V h).Index) :
    AnalyticOnNhd ℝ ((compactSystem B V h).V a) (Scene.square a) :=
  fun z hz => (h (a.val,z) ⟨a.property.1,Metric.ball_subset_closedBall hz⟩).comp
    (analyticAt_const.prod analyticAt_id)

theorem compact_velocity (hB : IsCompact B)
    (h : AnalyticOnNhd ℝ V (B ×ˢ Metric.closedBall (0 : Plane) 1)) :
    Known Scene.square (compactSystem B V h).V := by
  let S := compactSystem B V h
  have he : Encoded (Scene.square (α := S.Index)) := Scene.encoded
  let u := fun a : S.Index => a.val
  have hg := (Known.parameter he u).pair (Known.ident he)
  exact compact_known (K := B ×ˢ Metric.closedBall (0 : Plane) 1) hg
    (fun a _ hz => ⟨a.property.1,Metric.ball_subset_closedBall hz⟩)
    (hB.prod (isCompact_closedBall _ _)) h

theorem compact_directions (hB : IsCompact B)
    (h : AnalyticOnNhd ℝ V (B ×ˢ Metric.closedBall (0 : Plane) 1)) :
    PresentedDirections (compactSystem B V h) := by
  apply of_velocity_graph
  have hv := compact_velocity hB h
  have hk := (hB.prod (isCompact_closedBall (0 : Plane) 1)).image_of_continuousOn h.continuousOn
  apply Encoded.bounded hv ((isCompact_closedBall (0 : Plane) 1).prod hk)
  rintro a z ⟨hz,he⟩
  exact ⟨Metric.ball_subset_closedBall hz,
    ⟨(a.val,z.1),⟨a.property.1,Metric.ball_subset_closedBall hz⟩,he.symm⟩⟩

end Speissegger.Recovery
