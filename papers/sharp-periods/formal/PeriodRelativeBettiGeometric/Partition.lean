module

public import PeriodRelativeBettiGeometric.Piece
public import PeriodRelativeBettiGeometric.Select

@[expose] public section

/-!
# A finite stratification by smooth affine immersions with the frontier condition
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Geometric

open scoped BigOperators

open Set CategoryTheory AlgebraicGeometry
open scoped Classical

variable {S : Schemes.Space}

/-- The pieces partition the entire Zariski space in their support.
The closure of each piece is a union of pieces when W is closed. -/
structure Partition (S : Schemes.Space) (W : Set S.left) where
  pieces : Finset (Piece S)
  inside : ∀ T ∈ pieces, T.support ⊆ W
  covers : ∀ x ∈ W, ∃ T ∈ pieces, x ∈ T.support
  disjoint : ∀ T ∈ pieces, ∀ U ∈ pieces, T ≠ U → Disjoint T.support U.support
  frontier : ∀ T ∈ pieces, ∀ U ∈ pieces, Selectable.Uniform (closure T.support) U.support

theorem Selectable.closed {Z : Type} [TopologicalSpace Z] {C : Set Z} (h : IsClosed C) :
    Selectable (Selectable.Uniform C) :=
  (Selectable.opened h.isOpen_compl).mono fun _ hh _ hx _ hy => not_iff_not.mp (hh _ hx _ hy)

namespace Partition

variable {W : Set S.left} (T : Piece S) (P : Partition S (W \ T.support))

theorem separate {U : Piece S} (hu : U ∈ P.pieces) : Disjoint U.support T.support :=
  disjoint_left.mpr fun _ hx => (P.inside U hu hx).2

def add (ht : T.support ⊆ W) (hc : IsClosed (W \ T.support))
    (hf : ∀ U ∈ P.pieces, Selectable.Uniform (closure T.support) U.support) : Partition S W where
  pieces := insert T P.pieces
  inside := by
    rw [Finset.forall_mem_insert]
    exact ⟨ht,fun U h => (P.inside U h).trans sdiff_subset⟩
  covers x hx := by
    by_cases h : x ∈ T.support
    · exact ⟨T,Finset.mem_insert_self _ _,h⟩
    obtain ⟨U,hu,hx⟩ := P.covers x ⟨hx,h⟩
    exact ⟨U,Finset.mem_insert_of_mem hu,hx⟩
  disjoint := by
    simp only [Finset.forall_mem_insert]
    exact ⟨⟨fun h => (h rfl).elim,fun _ hu _ => (separate T P hu).symm⟩,
      fun U hu => ⟨fun _ => separate T P hu,P.disjoint U hu⟩⟩
  frontier := by
    simp only [Finset.forall_mem_insert]
    refine ⟨⟨fun _ hx _ hy => iff_of_true (subset_closure hx) (subset_closure hy),hf⟩,
      fun U hu => ⟨?_,P.frontier U hu⟩⟩
    have hh := closure_minimal (P.inside U hu) hc
    exact fun _ hx _ hy => iff_of_false (fun he => (hh he).2 hx) (fun he => (hh he).2 hy)

end Partition

variable [LocallyOfFiniteType S.hom] [CompactSpace S.left]

/-- Noetherian induction imposes every earlier frontier as an
additional test on all later pieces. -/
theorem partition (W : TopologicalSpace.Closeds S.left) {P : Set S.left → Prop} (h : Selectable P) :
    ∃ D : Partition S W, ∀ T ∈ D.pieces, P T.support := by
  let _ := noetherian S
  induction W using WellFoundedLT.induction generalizing P with
  | ind W ih =>
    by_cases he : (W : Set S.left).Nonempty
    · obtain ⟨U,ho,hu,hU⟩ := h _ he
      obtain ⟨T,hT,hc⟩ := peel W.isClosed ho hu
      let V : TopologicalSpace.Closeds S.left := ⟨W \ T.support,hc⟩
      have hv : V < W := by
        refine lt_of_le_of_ne sdiff_subset fun eq => ?_
        obtain ⟨x,hx⟩ := T.nonempty
        have hy : x ∈ V := eq.symm ▸ (hT hx).2
        exact hy.2 hx
      obtain ⟨D,hD⟩ := ih V hv (h.both (Selectable.closed (isClosed_closure (s := T.support))))
      refine ⟨Partition.add T D (hT.trans inter_subset_right) hc (fun _ e => (hD _ e).2),?_⟩
      change ∀ U ∈ insert T D.pieces, P U.support
      rw [Finset.forall_mem_insert]
      exact ⟨hU T.support hT,fun _ e => (hD _ e).1⟩
    exact ⟨⟨∅,by simp,fun x hx => (he ⟨x,hx⟩).elim,by simp,by simp⟩,by simp⟩

end SharpPeriods.RelativeBetti.Geometric
