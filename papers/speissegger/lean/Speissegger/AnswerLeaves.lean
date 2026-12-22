module

public import Speissegger.Answer.Remainder
public import Speissegger.Answer.Embedding

/-!
# Identification with the progression through an incident leaf

Both the regular output and the default branch are identified in
the independent language of the question.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Question
set_option autoImplicit false


variable {X : Space → Space} {W : Set Space} {C : Set (Set Space)} {x y : Space}

theorem nextLeaf.next (h : nextLeaf X W C x y) (hc : Sections W C) : next X W C x y := by
  obtain ⟨hx,hy,hxy,hx',hy',H,hH,a,b,γ,hi,hγ,hg,he,hp,hq⟩ := h
  have hs := (hc.2.2.2.1 H hH).1
  have hm : γ '' times a b ⊆ sphere := by
    rintro _ ⟨t,ht,rfl⟩
    exact hs (hγ t ht).2.2
  have hk : IsCompact (closure (γ '' times a b)) :=
    Sphere.globe_compact.of_isClosed_subset isClosed_closure
      (closure_minimal hm Sphere.globe_compact.isClosed)
  obtain ⟨p,q,hl,hr,he⟩ := leaf_property a b γ hi hg hk he
  have hxp : x = p := eq_of_nhds_neBot (hp.clusterPt.mono hl).neBot
  rw [he,← hxp] at hq
  have hyq : y = q := (mem_insert_iff.mp hq).resolve_left hxy.symm
  rw [← hxp] at hl
  rw [← hyq] at hr
  refine ⟨hx,hy,hxy,H,hH,hc.2.1 hx,hc.2.1 hy,hx',hy',a,b,γ,hi,?_,hl,hr⟩
  intro t ht
  obtain ⟨h₁,h₂,h₃⟩ := hγ t ht
  exact ⟨h₁,h₂,h₃,hs h₃⟩

theorem next.leaf (h : next X W C x y) (hX : AnalyticField X) (hc : Sections W C) :
    nextLeaf X W C x y := by
  obtain ⟨hx,hy,hxy,H,hH,h⟩ := h
  change Sphere.Passage X H x y at h
  obtain ⟨Y,he,ha⟩ := hX.intrinsic.extension
  have hy' := (h.congr he).travel (ha _ h.1).continuousAt (ha _ h.2.1).continuousAt
  obtain ⟨t,γ,hγ,h₀,h₁⟩ := (hy'.first.agree he.symm).travel
  have hi : (times (some 0) (some t)).Nonempty := nonempty_Ioo.mpr hγ.lt
  have hsep : γ 0 ∉ H := h₀.symm ▸ disjoint_left.mp (hc.2.2.2.2 H hH) hx
  have hg : IsEmbedding ((times (some 0) (some t)).domRestrict γ) :=
    segment_embedding hγ hX hsep (by rwa [h₀,h₁])
  have hl : Tendsto γ (leftEnd (some 0)) (𝓝 x) := by
    rw [← h₀]
    exact (hγ.deriv 0 (left_mem_Icc.mpr hγ.lt.le)).continuousAt.continuousWithinAt
  have hr : Tendsto γ (rightEnd (some t)) (𝓝 y) := by
    rw [← h₁]
    exact (hγ.deriv t (right_mem_Icc.mpr hγ.lt.le)).continuousAt.continuousWithinAt
  have hf := external_subset hi (continuousOn_iff_continuous_domRestrict.mpr hg.continuous) hl hr
  refine ⟨hx,hy,hxy,h.2.2.1,h.2.2.2.1,H,hH,some 0,some t,γ,hi,?_,hg,
    (Set.toFinite {x,y}).subset hf,hl.mapClusterPt,(right_endpoint hi).exterior hg hr.mapClusterPt⟩
  intro s hs
  exact ⟨hγ.deriv s (Ioo_subset_Icc_self hs),hγ.regular s (Ioo_subset_Icc_self hs),hγ.inside s hs⟩

end Speissegger.Question

namespace Speissegger
set_option autoImplicit false

theorem leaf_identification : Question.LeafEquivalence := by
  refine ⟨Question.leaf_property,fun X W C hX hC => ?_⟩
  have h (x y) : Question.nextLeaf X W C x y ↔ Question.next X W C x y :=
    ⟨fun h => h.next hC,fun h => h.leaf hX hC⟩
  refine ⟨h,?_⟩
  ext z
  simp only [Question.leafGraph,Question.forwardGraph,mem_ofPred_eq,h]

end Speissegger
