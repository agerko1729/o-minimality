module

public import PeriodRelativeBettiBaseChange.Reindex

@[expose] public section

/-!
# Connecting and restriction maps of the original rational cone commute with base change
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.BaseChange

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry LongExact Schemes TopologicalSpace Opposite
open scoped Schemes Geometric
attribute [local instance] HasDerivedCategory.standard

namespace OriginalLES

variable {S T : Space} [LocallyOfFiniteType S.hom] [LocallyOfFiniteType T.hom] [CompactSpace T.left]
    (u : T ⟶ S) (A : Triple S) (U : Opens (Point S))

abbrev alter (B : Node T) (p : B.X ⟶ T) := {B with p := p}

theorem point_value (P : Node S) (p : (P.change u).X ⟶ T) (h : p = (P.change u).p)
    (z : (alter (P.change u) p).space.bundle.total (inverse u U)) :
    ((reindex u (congrArg (alter (P.change u)) h) U).hom.right z).val =
      (along u z.val.1,along (pr₁ P.p u) z.val.2) := by
  subst p
  rfl

omit [LocallyOfFiniteType S.hom] [LocallyOfFiniteType T.hom] [CompactSpace T.left] in
theorem square (z : Point (Schemes.pull (A.i ≫ A.p) u)) :
    along (pr₁ A.p u) (along (pullMap A.p u A.i) z) = along A.i (along (pr₁ (A.i ≫ A.p) u) z) :=
  (Category.assoc z _ _).trans ((congrArg (z ≫ ·) (pullMap_fst A.p u A.i)).trans (Category.assoc z _ _).symm)

def tubes : ((A.change u).tube (inverse u U)).Map (A.tube U) := by
  let f (i : Tag) := reindex u (A.change_node u i) U
  refine Row.Map.ofPoints f (fun _ => rfl) fun z => ?_
  change (A.change u).OverPart (inverse u U) at z
  have he : ((f .part).hom.right z).val =
      (along u z.val.1,along (pr₁ (A.i ≫ A.p) u) z.val.2) :=
    point_value u U (A.node .part) _ (pullMap_snd A.p u A.i) z
  apply Subtype.ext
  change (along u z.val.1,along (pr₁ A.p u) (along (pullMap A.p u A.i) z.val.2)) =
    (((f .part).hom.right z).val.1,along A.i ((f .part).hom.right z).val.2)
  rw [he]
  exact Prod.ext rfl (square u A z.val.2)

def onPair (j : Degree) := base u (A.change_node u j.tag) j.k

theorem compatible (j : Degree) :
    onPair u A j ≫ (A.change u).arrow j = (pullQ u).map (A.arrow j) ≫ onPair u A j.next := by
  apply commutes u (A.change_node u _) (A.change_node u _) (A.operation j) ((A.change u).operation j)
  refine NatTrans.ext (funext fun U => ?_)
  have he (t : Degree) : (onPre u (A.change_node u t.tag) t.k).app U = (tubes u A U.unop).arrow ℚ t :=
    open_eq u (A.change_node u t.tag) t.k U.unop
  rw [NatTrans.comp_app,NatTrans.comp_app,he,he]
  exact (tubes u A U.unop).natural ℚ j

omit [LocallyOfFiniteType S.hom] in
theorem proper_node [IsProper A.p.left] (t : Tag) : IsProper (A.node t).p.left := by
  cases t with
  | rel => exact inferInstanceAs (IsProper A.p.left)
  | whole => exact inferInstanceAs (IsProper A.p.left)
  | part => exact inferInstanceAs (IsProper (A.i.left ≫ A.p.left))

theorem proper_iso [IsProper A.p.left] (j : Degree) : IsIso (onPair u A j) := by
  let _ := proper_node A j.tag
  exact base_iso _ _ _ (proper_computes _ _)

theorem open_iso (h : Topology.IsOpenEmbedding (along u)) (j : Degree) : IsIso (onPair u A j) :=
  base_iso _ _ _ (opened_computes _ _ h)

end OriginalLES

end SharpPeriods.RelativeBetti.BaseChange
