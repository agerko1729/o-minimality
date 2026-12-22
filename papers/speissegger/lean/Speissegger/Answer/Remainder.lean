module

public import Speissegger.Answer.TimeEnds

/-! # Limits of embedded intervals with finite external frontier -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Question
set_option autoImplicit false


variable {E : Type} [MetricSpace E] {I : Set ℝ} {l : Filter ℝ} {f : ℝ → E} {p q : E}

lemma Endpoint.exterior (h : Endpoint I l) (hf : IsEmbedding (I.domRestrict f))
    (hp : MapClusterPt p l f) : p ∈ external (f '' I) := by
  refine ⟨hp.clusterPt.mem_closure_of_mem _ (image_mem_map h.inside),?_⟩
  rintro ⟨t,ht,rfl⟩
  obtain ⟨V,hvo,hv,hl⟩ := h.avoids t ht
  have hi : IsOpen ((Subtype.val : I → ℝ) ⁻¹' V) := hvo.preimage continuous_subtype_val
  obtain ⟨U,hu,he⟩ := hf.isInducing.isOpen_iff.mp hi
  have he' (s : ℝ) (hs : s ∈ I) : f s ∈ U ↔ s ∈ V := Set.ext_iff.mp he ⟨s,hs⟩
  have h₀ := hp.frequently (hu.mem_nhds ((he' t ht).mpr hv))
  obtain ⟨r,hr,hri,hrv⟩ := (h₀.and_eventually (inter_mem h.inside hl)).exists
  exact hrv ((he' r hri).mp hr)

lemma Endpoint.limit [l.NeBot] (h : Endpoint I l) (hf : IsEmbedding (I.domRestrict f))
    (hc : IsCompact (closure (f '' I))) (he : (external (f '' I)).Finite) :
    ∃ p ∈ external (f '' I), Tendsto f l (𝓝 p) := by
  let R := external (f '' I)
  have hcont : ContinuousOn f I := continuousOn_iff_continuous_domRestrict.mpr hf.continuous
  have hmem : ∀ᶠ t in l, f t ∈ closure (f '' I) :=
    eventually_of_mem h.inside fun _ hx => subset_closure (mem_image_of_mem _ hx)
  obtain ⟨p,_,hp⟩ := hc.exists_mapClusterPt_of_frequently hmem.frequently
  refine ⟨p,h.exterior hf hp,hc.tendsto_nhds_of_unique_mapClusterPt hmem ?_⟩
  intro q _ hq
  by_contra hn
  have hd : Disjoint {p} (R \ {p}) := disjoint_left.mpr fun _ hx hy => hy.2 hx
  obtain ⟨U,V,hu,hv,hpU,hqV,hd⟩ :=
    SeparatedNhds.of_isCompact_isCompact isCompact_singleton (he.subset sdiff_subset).isCompact hd
  have hR : R ⊆ U ∪ V := by
    intro r hr
    by_cases hh : r = p
    · exact .inl (hpU hh)
    exact .inr (hqV ⟨hr,hh⟩)
  have hk : Tendsto f l (𝓝ˢ R) :=
    hc.tendsto_nhdsSet_of_mapClusterPt hmem (fun _ _ h' => h.exterior hf h')
  obtain ⟨J,hJ,hs,hconn⟩ := h.basis _ (hk ((hu.union hv).mem_nhdsSet.mpr hR))
  have hmeet (x : E) (T : Set E) (hx : MapClusterPt x l f) (ht : T ∈ 𝓝 x) :
      ((f '' J) ∩ T).Nonempty := by
    obtain ⟨r,hr,hr'⟩ := ((hx.frequently ht).and_eventually hJ).exists
    exact ⟨f r,mem_image_of_mem _ hr',hr⟩
  have heq : f '' J ⊆ U ∪ V := by rintro _ ⟨t,ht,rfl⟩; exact (hs ht).1
  obtain ⟨x,_,hxu,hxv⟩ := (hconn.image f (hcont.mono fun _ ht => (hs ht).2)) U V hu hv heq
    (hmeet p U hp (hu.mem_nhds (hpU rfl))) (hmeet q V hq (hv.mem_nhds (hqV ⟨h.exterior hf hq,hn⟩)))
  exact disjoint_left.mp hd hxu hxv

lemma external_subset {a b : Option ℝ} (hi : (times a b).Nonempty) (hc : ContinuousOn f (times a b))
    (hp : Tendsto f (leftEnd a) (𝓝 p)) (hq : Tendsto f (rightEnd b) (𝓝 q)) :
    external (f '' times a b) ⊆ {p,q} := by
  intro x hx
  by_contra hn
  have hd : Disjoint {x} {p,q} := disjoint_singleton_left.mpr hn
  obtain ⟨U,V,hu,hv,hxU,hpqV,hd⟩ := SeparatedNhds.of_isCompact_isCompact isCompact_singleton
    (Set.toFinite {p,q}).isCompact hd
  obtain ⟨s,hs,hl⟩ := left_tail hi (hp (hv.mem_nhds (hpqV (mem_insert _ _))))
  obtain ⟨t,ht,hr⟩ := right_tail hi (hq (hv.mem_nhds (hpqV (mem_insert_of_mem _ rfl))))
  have hk : Icc s t ⊆ times a b := (times_ordered _ _).out hs ht
  let S := f '' Icc s t
  have hS : IsClosed S := (isCompact_Icc.image_of_continuousOn (hc.mono hk)).isClosed
  have hh : x ∈ U \ S := ⟨hxU rfl,fun h => hx.2 (image_mono hk h)⟩
  obtain ⟨_,⟨hU,hx'⟩,r,hr',rfl⟩ := mem_closure_iff.mp hx.1 (U \ S) (hu.inter hS.isOpen_compl) hh
  rcases lt_or_ge r s with hh | hh
  · exact disjoint_left.mp hd hU (hl ⟨hr'.1,hh⟩)
  rcases lt_or_ge t r with h | h
  · exact disjoint_left.mp hd hU (hr ⟨h,hr'.2⟩)
  exact hx' ⟨r,⟨hh,h⟩,rfl⟩

theorem leaf_property : LeafProperty := by
  intro E _ a b γ I hi hg hc he
  obtain ⟨p,hp,hl⟩ := (left_endpoint hi).limit hg hc he
  obtain ⟨q,hq,hr⟩ := (right_endpoint hi).limit hg hc he
  refine ⟨p,q,hl,hr,Subset.antisymm ?_ (insert_subset hp (singleton_subset_iff.mpr hq))⟩
  exact external_subset hi (continuousOn_iff_continuous_domRestrict.mpr hg.continuous) hl hr

end Speissegger.Question
