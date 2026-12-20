module

public import PeriodRelativeBettiGeometric.Partition
public import PeriodAlgebraicBundle.Atlas

@[expose] public section

/-!
# Algebraic strata of pure relative dimension
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Perverse

open scoped BigOperators

open Set CategoryTheory AlgebraicGeometry
open scoped Classical Schemes
open RelativeBetti.Geometric

variable {S : Schemes.Space}

theorem dimension (R : Type) [CommRing R] [Algebra ℂ R] [h : Algebra.IsStandardSmooth ℂ R] :
    ∃ d, SmoothOfRelativeDimension d (Schemes.affine R).hom := by
  obtain ⟨ι,σ,hs,hi,⟨P⟩⟩ := h.out
  let _ := hs
  let _ := hi
  let d := P.dimension
  refine ⟨d,(HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension d)
    (φ := CommRingCat.ofHom (algebraMap ℂ R))).mpr ?_⟩
  exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
    ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap d).mpr (P.isStandardSmoothOfRelativeDimension rfl))

def Pure (P : Piece S) := ∃ d, SmoothOfRelativeDimension d P.space.hom

theorem shrink (T : Piece S) : ∃ P : Piece S, Pure P ∧
    ∃ O : Set S.left, IsOpen O ∧ P.support = O ∩ T.support := by
  obtain ⟨_,x,_⟩ := T.nonempty
  obtain ⟨V,hx,_,hV⟩ := AlgebraicBundle.Op.standard ⊤ x (Set.mem_univ _)
  let A := AlgebraicBundle.Op.chart V
  have he : A.support = V.val := Schemes.Chart.support_open_eq _ _
  have ha : A.support.Nonempty := ⟨x,he.symm ▸ hx⟩
  let g := A.enter ≫ T.enter
  have hg : range g.left = T.enter.left '' A.support := range_comp_left A.enter T.enter
  let _ : Algebra.IsStandardSmooth ℂ A.ring := hV
  obtain ⟨d,hd⟩ := dimension A.ring
  let _ := hd
  let P : Piece S := {
    space := Schemes.affine A.ring, smooth := SmoothOfRelativeDimension.smooth d _,
    enter := g, immersed := inferInstanceAs (IsImmersion (A.enter.left ≫ T.enter.left)),
    nonempty := hg.symm ▸ ha.image T.enter.left }
  obtain ⟨O,ho,h⟩ := T.enter.left.isEmbedding.isInducing.isOpen_iff.mp A.support_open
  exact ⟨P,⟨d,hd⟩,O,ho,hg.trans (h ▸ image_preimage_eq_inter_range)⟩

variable [LocallyOfFiniteType S.hom] [CompactSpace S.left]

/-- The frontier condition is retained when each open piece is
shrunk to a standard smooth chart of pure dimension. -/
theorem partition (W : TopologicalSpace.Closeds S.left) {P : Set S.left → Prop} (h : Selectable P) :
    ∃ D : Partition S W, ∀ T ∈ D.pieces, Pure T ∧ P T.support := by
  let _ := noetherian S
  induction W using WellFoundedLT.induction generalizing P with
  | ind W ih =>
    by_cases he : (W : Set S.left).Nonempty
    · obtain ⟨U,ho,hu,hU⟩ := h _ he
      obtain ⟨B,hB,hBc⟩ := peel W.isClosed ho hu
      obtain ⟨T,hp,O,hO,he⟩ := shrink B
      have hT : T.support ⊆ U ∩ W := he.subset.trans (inter_subset_right.trans hB)
      have hc : IsClosed (W \ T.support) := by
        rw [he,sdiff_inter]
        exact (W.isClosed.sdiff hO).union hBc
      let V : TopologicalSpace.Closeds S.left := ⟨W \ T.support,hc⟩
      have hv : V < W := by
        refine lt_of_le_of_ne sdiff_subset fun eq => ?_
        obtain ⟨x,hx⟩ := T.nonempty
        have hy : x ∈ V := eq.symm ▸ (hT hx).2
        exact hy.2 hx
      obtain ⟨D,hD⟩ := ih V hv (h.both (Selectable.closed (isClosed_closure (s := T.support))))
      refine ⟨Partition.add T D (hT.trans inter_subset_right) hc (fun _ e => (hD _ e).2.2),?_⟩
      change ∀ U ∈ insert T D.pieces, Pure U ∧ P U.support
      rw [Finset.forall_mem_insert]
      exact ⟨⟨hp,hU T.support hT⟩,fun _ e => ⟨(hD _ e).1,(hD _ e).2.1⟩⟩
    exact ⟨⟨∅,by simp,fun x hx => (he ⟨x,hx⟩).elim,by simp,by simp⟩,by simp⟩

end SharpPeriods.RelativeBetti.Perverse
