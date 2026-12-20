module

public import PeriodRelativeBettiBaseChange.Generic

@[expose] public section

/-!
# A simultaneous dense open with compatible products over every contractible test space
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.BaseChange

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry LongExact Schemes Set TopologicalSpace
open scoped Schemes Geometric Classical AffineRings

variable {S : Space} {I : Type}

theorem origin_continuous : Continuous (Schemes.origin : Point S → S.left) := by
  refine continuous_def.mpr fun U hU => isOpen_iff_mem_nhds.mpr fun x hx => ?_
  obtain ⟨C,hc,hs⟩ := smaller hU hx
  exact Filter.mem_of_superset (C.embedding.isOpen_range.mem_nhds (C.image.superset hc))
    (fun _ hy => hs (C.image.subset hy))

variable (P : I → Node S)

theorem disjointUnion {U V : Set S.left} (hU : IsOpen U) (hV : IsOpen V) (hd : Disjoint U V)
    (p : Simultaneous P U) (q : Simultaneous P V) : Simultaneous P (U ∪ V) := by
  intro i B _ _ g hg
  have hf := origin_continuous.comp g.continuous
  have hh : range (Schemes.origin ∘ g) ⊆ U ∪ V := range_subset_iff.mpr hg
  rcases (isPreconnected_range hf).subset_or_subset hU hV hd hh with h | h
  · exact p i B g fun b => h ⟨b,rfl⟩
  · exact q i B g fun b => h ⟨b,rfl⟩

variable [LocallyOfFiniteType S.hom] [CompactSpace S.left] [Finite I]

theorem dense_support : ∃ D : Set S.left, IsOpen D ∧ Dense D ∧ Simultaneous P D := by
  let _ := Geometric.noetherian S
  have he : Simultaneous P ∅ := fun i B _ _ g hg => False.elim (hg (Classical.arbitrary B))
  obtain ⟨U,hu,hm⟩ := wellFounded_gt.has_min {U : Opens S.left | Simultaneous P U} ⟨⊥,he⟩
  refine ⟨U,U.isOpen,?_,hu⟩
  rw [dense_iff_inter_open]
  intro W hw hn
  by_contra h
  obtain ⟨x,hx,V,⟨hv,hs⟩,hx'⟩ := (dense_iff_inter_open.mp (generic_dense P)) W hw hn
  let B : Opens S.left := ⟨V ∩ W,hv.inter hw⟩
  have hB : Simultaneous P B := fun i => (hs i).mono (preimage_mono inter_subset_left)
  have hd : Disjoint (U : Set S.left) B := disjoint_left.mpr fun _ h₁ h₂ => h ⟨_,h₂.2,h₁⟩
  refine hm (U ⊔ B) (disjointUnion P U.isOpen B.isOpen hd hu hB) (lt_of_le_of_ne le_sup_left ?_)
  intro heq
  have hy : x ∈ U := heq.symm ▸ (show x ∈ U ⊔ B from Or.inr ⟨hx',hx⟩)
  exact h ⟨x,hx,hy⟩

end SharpPeriods.RelativeBetti.BaseChange
