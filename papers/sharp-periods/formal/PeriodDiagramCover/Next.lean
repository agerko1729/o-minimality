module

public import PeriodDiagramCover.Filler

@[expose] public section

/-!
# Descent along the entire diagram persists when cells are attached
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

open Boundary
variable [Finite I]
abbrev extend (f : S.reach i j) := (Commutes.extend (square T hk f))
abbrev larger (i : I) := (T.obj i).next (faces T hk i) (lifts T hk i)

def next : Model S N (k+1) where
  obj := larger T hk
  map := extend T hk
  base {i j} f := by
    let z := Nat.zero_le N
    have he : (faces T hk i).Commutes (faces T hk j) (T.map f) (send T hk f) := square T hk f
    change ((T.obj i).base.hom ≫ (faces T hk i).incl.app 0 z) ≫ he.extend.app 0 z =
      f.val ≫ ((T.obj j).base.hom ≫ (faces T hk j).incl.app 0 z)
    rw [Category.assoc,he.lifts_map,← Category.assoc,T.base,Category.assoc]
  id' i n hn := by
    change step (k := k) (T.map (identity S i)) (send T hk (identity S i)) hn = 𝟙 _
    apply Attach.ext
    · rw [Category.comp_id,old_step,T.id',Category.id_comp]
    · intro u
      rw [Category.comp_id,new_step,unit,Category.id_comp]
  comp' f g n hn := by
    let t := compose S f g
    change step (k := k) (T.map t) (send T hk t) hn =
      step (T.map f) (send T hk f) hn ≫ step (T.map g) (send T hk g) hn
    apply Attach.ext
    · rw [← Category.assoc,old_step,old_step,Category.assoc,old_step,show t = compose S f g from rfl,
        T.comp',Category.assoc]
    · intro u
      rw [← Category.assoc,new_step,new_step,Category.assoc,new_step,show t = compose S f g from rfl,
        chain,Category.assoc]

variable (S) (N)

theorem partial_cover (k : ℕ) (h : k ≤ N) : Nonempty (Model S N k) := by
  induction k with
  | zero => exact ⟨start S N⟩
  | succ k ih =>
    have e := (Nat.le_succ k).trans h
    exact ⟨next (ih e).some e⟩

theorem exists_cover : Nonempty (Model S N N) := partial_cover S N N le_rfl

end SharpPeriods.DiagramCover
