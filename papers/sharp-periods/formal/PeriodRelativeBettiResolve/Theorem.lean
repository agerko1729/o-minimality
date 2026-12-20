module

public import PeriodRelativeBettiResolve.Augment
public import PeriodHypercover.Pair
public import PeriodSchemes.Closed

@[expose] public section

/-!
# Smooth affine resolutions compute actual singular scheme pairs
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent.Pair

open scoped BigOperators

open Set Topology CategoryTheory AlgebraicGeometry Schemes Hypercover
open scoped Schemes

variable {N k : ℕ} {D E : Truncated N} (f : Hom E D) {X Y : Space}
  (i : Y ⟶ X) (u : X ≅ D.X 0) (v : Y ≅ E.X 0) (w : v.hom ≫ f.app 0 (Nat.zero_le N) = i ≫ u.hom)

def target : Target (X := pointSpace X) N (Coskeleton.map f) := fun c h =>
  (Coskeleton.functor (dest f u.inv c h)).comp (asMap (entry f c h).symm)

theorem target_first (hn : 0 < N) : target f u (.a 0) hn = (Coskeleton.span f i u v w).first := by
  apply ContinuousMap.ext
  intro x
  obtain ⟨y,rfl⟩ := (Coskeleton.original D le_rfl (n := 1) hn).surjective x
  change (Coskeleton.original D le_rfl hn).symm ((Coskeleton.original D le_rfl hn) y) ≫ D.toBase u.inv hn =
    (Coskeleton.original D le_rfl (Nat.zero_le N)).symm
      (Coskeleton.act D le_rfl (skip 0) (Coskeleton.original D le_rfl hn y)) ≫ u.inv
  rw [Coskeleton.original_act D le_rfl (Nat.zero_le N),Homeomorph.symm_apply_apply,Homeomorph.symm_apply_apply]
  change y ≫ D.map _ _ (Hypercover.zero 1) ≫ u.inv = (y ≫ D.map _ _ (skip 0)) ≫ u.inv
  rw [Category.assoc,Subsingleton.elim (skip 0) (Hypercover.zero 1)]

/-- No smoothness of the terms is needed for descent. The
positive terms through k+2 vertices suffice for degree k. -/
theorem resolution (w : v.hom ≫ f.app 0 (Nat.zero_le N) = i ≫ u.hom)
    (hi : IsEmbedding (along i)) (hd : D.Bounded) (he : E.Bounded) (cd : D.Covers) (ce : E.Covers)
    (hk : k+2 ≤ N) :
    Resolves (full f) (range (along i)) (projections f u.inv) k := by
  have H := computes (Coskeleton.span f i u v w) (Coskeleton.acyclic E he ce le_rfl)
    (Coskeleton.acyclic D hd cd le_rfl) hi hk (target f u) (target_first f i u v w (by omega))
  refine (model f).move ?_ H
  exact fun j x => congrArg (along (into f u.inv j)) ((entry f _ (slot_le N j)).symm_apply_apply x).symm

variable [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsClosedImmersion i.left]

theorem resolves (C : Hypercover.Pair i N N) (hk : k+2 ≤ N) :
    Resolves (full C.map) (range (along i)) (projections C.map C.ambient.base.inv) k := by
  have : LocallyOfFiniteType Y.hom := by rw [← i.w]; infer_instance
  have : CompactSpace Y.left := QuasiCompact.compactSpace_of_compactSpace i.left
  exact resolution C.map i C.ambient.base C.marked.base C.base (closed_embedding i).isEmbedding
    C.ambient.bounded C.marked.bounded C.ambient.covers C.marked.covers hk

def Claims : Prop := ∀ {X Y : Space} [LocallyOfFiniteType X.hom] [CompactSpace X.left]
    (i : Y ⟶ X) [IsClosedImmersion i.left] (N : ℕ),
    ∃ C : Hypercover.Pair i N N, (full C.map).Cancel ∧ ∀ k, k+2 ≤ N →
      Resolves (full C.map) (range (along i)) (projections C.map C.ambient.base.inv) k

theorem verified : Claims := by
  intro X Y _ _ i _ N
  obtain ⟨C⟩ := Hypercover.closed i N
  exact ⟨C,(ladder C.map).scheme_cancel,fun _ => resolves i C⟩

end SharpPeriods.Hyperdescent.Pair
