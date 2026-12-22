module

public import Speissegger.Answer.Orientation
public import Speissegger.Correspondence.GraphEdges

/-! # Identification of the backward and forward progression graphs -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Question
set_option autoImplicit false


variable {X : Space → Space} {W H : Set Space} {C : Set (Set Space)} {x y : Space}

theorem passage.reverse (h : passage X H x y) (hX : AnalyticField X) :
    passage (-X) H y x := by
  change Sphere.Passage X H x y at h
  obtain ⟨Y,he,ha⟩ := hX.ambient.2
  obtain ⟨t,γ,h,h₀,h₁⟩ := h.travel_of_agree he ha
  have hm (s) (hs : s ∈ Icc 0 t) : t-s ∈ Icc 0 t := by constructor <;> linarith [hs.1,hs.2]
  have ht : Sphere.Segment (-X) H (fun s => γ (t-s)) 0 t := by
    refine ⟨h.lt,fun s hs => (h.deriv _ (hm s hs)).comp_const_sub t s,
      fun s hs => neg_ne_zero.mpr (h.regular _ (hm s hs)),?_,fun s hs => h.surface (hm s hs)⟩
    intro s hs
    apply h.inside
    constructor <;> linarith [hs.1,hs.2]
  change Sphere.Passage (-X) H y x
  simpa only [sub_zero,sub_self,h₀,h₁] using ht.travel.passage

theorem next.reverse (h : next X W C x y) (hX : AnalyticField X) : next (-X) W C y x := by
  obtain ⟨hx,hy,hxy,H,hH,h⟩ := h
  exact ⟨hy,hx,hxy.symm,H,hH,h.reverse hX⟩

theorem reverse_iff (hX : AnalyticField X) : next X W C x y ↔ next (-X) W C y x := by
  refine ⟨fun h => h.reverse hX,fun h => ?_⟩
  simpa only [neg_neg] using h.reverse hX.neg

theorem backward_eq (hX : AnalyticField X) : backwardGraph X W C = forwardGraph (-X) W C := by
  ext z
  simp only [backwardGraph,forwardGraph,mem_ofPred_eq,reverse_iff hX]

end Speissegger.Question

namespace Speissegger
set_option autoImplicit false

theorem orientation_identification : Question.OrientationEquivalence := by
  refine ⟨fun _ => ⟨fun h => h.ambient,fun h => h.intrinsic⟩,fun X hX => ?_⟩
  refine ⟨hX.neg,hX.ambient.chart,fun H I γ hs =>
    ⟨fun h => h.oriented hX hs,fun h => h.positiveTangent hX hs⟩,fun W C hC => ?_⟩
  refine ⟨fun _ _ => Question.reverse_iff hX,Question.backward_eq hX,fun x => ?_⟩
  rw [Question.backward_eq hX]
  exact Question.forward_unique hX.neg hC x

end Speissegger
