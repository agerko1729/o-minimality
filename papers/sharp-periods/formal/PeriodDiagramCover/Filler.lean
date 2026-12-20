module

public import PeriodDiagramCover.Union

@[expose] public section

/-!
# Compatible algebraic boundary fillers throughout the finite diagram
-/

noncomputable section

open Set Filter Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry

namespace SharpPeriods.DiagramCover

open Schemes Hypercover Hypercover.Truncated
open scoped Schemes
variable {I : Type}
variable {S : Family I} {N k : ℕ} (T : Model S N k) (hk : k ≤ N)
variable {i j l : I}

def faces (j : I) : (T.obj j).D.Boundary hk (k+1) (cells T hk j) where
  get h u := SmoothCover.desc (pieces T hk j) fun p => ((seed T hk p.1).edge.map (T.map p.2)).get h u
  agree h e a b := by
    apply SmoothCover.hom_ext
    intro p
    rw [← Category.assoc,SmoothCover.inj_desc,SmoothCover.inj_desc]
    exact ((seed T hk p.1).edge.map (T.map p.2)).agree h e a b

theorem restriction (f : S.reach i j) {n : ℕ} (hn : n ≤ k) (u : Arrow n (k+1)) :
    add T hk f ≫ (faces T hk j).get hn u = (seed T hk i).edge.get hn u ≫ (T.map f).app n (hn.trans hk) :=
  SmoothCover.inj_desc (pieces T hk j) (fun p => ((seed T hk p.1).edge.map (T.map p.2)).get hn u) ⟨i,f⟩

theorem square (f : S.reach i j) :
    (faces T hk i).Commutes (faces T hk j) (T.map f) (send T hk f) := by
  intro n h u
  apply SmoothCover.hom_ext
  rintro ⟨a,p⟩
  change add T hk p ≫ _ = add T hk p ≫ _
  rw [← Category.assoc, ← Category.assoc, sent, restriction, restriction, T.comp', Category.assoc]

theorem lifts (i : I) : Lifts (faces T hk i).realize := by
  let t := add T hk (identity S i)
  have e : (seed T hk i).edge.realize = (faces T hk i).realize ∘ along t := by
    funext p
    apply Subtype.ext
    funext n u
    change p ≫ (seed T hk i).edge.get _ u = (p ≫ add T hk (identity S i)) ≫ (faces T hk i).get _ u
    rw [Category.assoc,restriction,T.id',Category.comp_id]
  exact Lifts.of_comp (e ▸ (seed T hk i).lifts) (continuous_along _)

instance (i : I) : Smooth (cells T hk i).hom := by
  have : ∀ p : sources S i, Smooth (pieces T hk i p).hom := fun _ => inferInstance
  infer_instance

instance [Finite I] (i : I) : IsAffine (cells T hk i).left := by
  have : ∀ p : sources S i, IsAffine (pieces T hk i p).left := fun _ => inferInstance
  infer_instance

end SharpPeriods.DiagramCover
