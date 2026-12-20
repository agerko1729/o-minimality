module

public import PeriodGeometricStrata.Site
public import PeriodStrata
public import PeriodRelativeBettiGeometric.Partition

@[expose] public section

/-!
# Selecting an integral affine open in a closed subset
-/

noncomputable section

open Set Filter Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry

namespace SharpPeriods.GeometricStrata

open scoped Schemes
open SharpPeriods.RelativeBetti.Geometric

variable {S : Schemes.Space}

open TopologicalSpace

variable [LocallyOfFiniteType S.hom] [CompactSpace S.left]

/-- The tests are required on all subpieces. This permits further
geometric shrinking inside the chosen irreducible component. -/
theorem integral (W : Closeds S.left) (hw : W ≠ ⊥) {P : Set S.left → Prop} (h : Selectable P) :
    ∃ A : Site S, A.support ⊆ W ∧ IsClosed ((W : Set S.left) \ A.support) ∧
      ∀ Q ⊆ A.support, P Q := by
  have := noetherian S
  obtain ⟨L,V,hL,hV,he⟩ := Strata.component W hw
  have hn : ((W : Set S.left) \ V).Nonempty := Set.sdiff_nonempty.mpr hV.not_ge
  obtain ⟨U,hU,⟨x,hx,hxW,hxV⟩,hu⟩ := h _ hn
  let O : Opens S.left := ⟨U ∩ (V : Set S.left)ᶜ,hU.inter V.isClosed.isOpen_compl⟩
  obtain ⟨B,hb,hBO⟩ := AlgebraicBundle.Op.neighborhood O x ⟨hx,hxV⟩
  let D := AlgebraicBundle.Op.chart B
  have hd : D.support = (B.val : Set S.left) := B.property.range_fromSpec
  have ew : (W : Set S.left) = (L : Set S.left) ∪ V := congrArg (fun Z : Closeds S.left => (Z : Set S.left)) he.symm
  have hxL : x ∈ L := (ew.subset hxW).resolve_right hxV
  let T : Set (PrimeSpectrum D.ring) := D.enter.left ⁻¹' (L : Set S.left)
  have ht : IsIrreducible T := hL.preimage D.enter.left.isOpenEmbedding ⟨x,hxL,hd.superset hb⟩
  let I := PrimeSpectrum.vanishingIdeal T
  have : I.IsPrime := PrimeSpectrum.isIrreducible_iff_vanishingIdeal_isPrime.mp ht
  let c := Schemes.cut I
  have : IsClosedImmersion c.left := closed_cut I
  let A : Site S := {
    R := D.ring ⧸ I, enter := c ≫ D.enter
    imm := inferInstanceAs (IsImmersion (c.left ≫ D.enter.left)) }
  have hs : A.support = (L : Set S.left) ∩ D.support := by
    rw [show A.support = range (c ≫ D.enter).left from rfl,range_comp_left,
      show range c.left = D.enter.left ⁻¹' (L : Set S.left) from
        cut_range (L.isClosed.preimage D.enter.left.continuous),image_preimage_eq_inter_range]
    rfl
  have e : A.support = (W : Set S.left) ∩ D.support := by
    rw [hs,ew]
    exact subset_antisymm (inter_subset_inter_left _ subset_union_left)
      (fun y hy => ⟨hy.1.resolve_right (hBO (hd.subset hy.2)).2,hy.2⟩)
  refine ⟨A,e.subset.trans inter_subset_left,?_,fun Q hQ => hu Q fun y hy => ?_⟩
  · rw [e,inter_comm,sdiff_inter_self_eq_sdiff]
    exact W.isClosed.sdiff D.support_open
  · obtain ⟨hw',hd'⟩ := e.subset (hQ hy)
    exact ⟨(hBO (hd.subset hd')).1,hw',(hBO (hd.subset hd')).2⟩

end SharpPeriods.GeometricStrata
