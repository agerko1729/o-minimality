module

public import PeriodDiagramCover.Network

@[expose] public section

/-!
# Face and diagram maps to the original algebraic pair
-/

noncomputable section

open Set Filter Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry

namespace SharpPeriods.DiagramCover

open Schemes
open scoped Schemes
variable {G : Diagram.Shape}
open AlgebraicBundleDiagram Hypercover
variable {K : Type} [CommRing K] [Algebra ℂ K] (S : Rings K G)
  [∀ i, Algebra.FiniteType ℂ (S.R i)]
variable {N : ℕ} (M : Resolution S N) (i j : G.Node) {n m : ℕ}

abbrev aug (hn : n ≤ N) : (M.obj i).D.X n ⟶ scheme S i :=
  (M.obj i).D.toBase (M.obj i).base.inv hn
abbrev projection (hn : n ≤ N) := aug S M i hn ≫ param S i

abbrev horizontal (e : G.Edge i j) := M.map (edge S i j e)

theorem square_aug (e : G.Edge i j) (hn : n ≤ N) :
    (horizontal S M i j e).app n hn ≫ aug S M i hn = aug S M j hn ≫ arrow S i j e := by
  let a := horizontal S M i j e
  have h : a.app 0 (Nat.zero_le _) ≫ (M.obj i).base.inv = (M.obj j).base.inv ≫ arrow S i j e := by
    apply (cancel_epi (M.obj j).base.hom).mp
    erw [← Category.assoc,show (M.obj j).base.hom ≫ a.app 0 _ = arrow S i j e ≫ (M.obj i).base.hom
      from M.base (edge S i j e),Category.assoc,Iso.hom_inv_id,Category.comp_id,Iso.hom_inv_id_assoc]
  change a.app n hn ≫ (M.obj i).D.aug hn ≫ (M.obj i).base.inv =
    ((M.obj j).D.aug hn ≫ (M.obj j).base.inv) ≫ arrow S i j e
  erw [← Category.assoc,← a.aug,Category.assoc,h]
  exact (Category.assoc _ _ _).symm

theorem square_base (e : G.Edge i j) (hn : n ≤ N) :
    (horizontal S M i j e).app n hn ≫ projection S M i hn = projection S M j hn := by
  unfold projection
  rw [← Category.assoc,square_aug,Category.assoc,arrow_param]

theorem face_aug (hm : m ≤ N) (hn : n ≤ N) (e : Arrow m n) :
    (M.obj i).D.map hm hn e ≫ aug S M i hm = aug S M i hn :=
  (M.obj i).D.map_toBase (M.obj i).base.inv hm hn e

theorem face_base (hm : m ≤ N) (hn : n ≤ N) (e : Arrow m n) :
    (M.obj i).D.map hm hn e ≫ projection S M i hm = projection S M i hn := by
  unfold projection
  rw [← Category.assoc,face_aug]

end SharpPeriods.DiagramCover
