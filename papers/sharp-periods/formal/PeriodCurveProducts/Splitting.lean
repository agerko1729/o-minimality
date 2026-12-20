module

public import PeriodCurveProducts.Generation

@[expose] public section

/-!
# Integral splitting and complex Betti pullback
-/

noncomputable section

namespace SharpPeriods.CurveProducts

open Set Function CategoryTheory
open PathCocycles (Arc Closed Primitive)
open PathHomology (Returns Cocycle marked)
open Cycles.Transport (pair)
open scoped Classical Topology
set_option autoImplicit false

open DeligneExcision (move)
open RelativeBetti (pull)
open PathHomology (path push)
variable {X Y:Type} [TopologicalSpace X] [TopologicalSpace Y] {A:Set X} {B:Set Y}
  (C:Slices A B)
variable [PathConnectedSpace X] [PathConnectedSpace Y]
theorem split_homology (R:Type) [CommRing R] :
    push R (px A B≫across C)+push R (py A B≫upward C)=LinearMap.id := by
  apply LinearMap.ext_on (spans C R)
  rintro _ ⟨i,rfl⟩
  refine (congrArg₂ (·+·) (PathHomology.map_path R (px A B≫across C) _ (returns C i))
    (PathHomology.map_path R (py A B≫upward C) _ (returns C i))).trans ?_
  let T := pair (A×ˢB)
  have z := constant R T (C.x,C.y)
  cases i with
  | inl p =>
    change path T R (arcs C (.inl p)) (returns C (.inl p))+
      path T R (ContinuousMap.const unitInterval (C.x,C.y)) (.inl rfl)=_
    rw [z,add_zero];rfl
  | inr q =>
    change path T R (ContinuousMap.const unitInterval (C.x,C.y)) (.inl rfl)+
      path T R (arcs C (.inr q)) (returns C (.inr q))=_
    rw [z,zero_add];rfl

theorem splits (v:RelativeBetti.Cohomology (pair (A×ˢB)) 1) :
    pull 1 (px A B) (pull 1 (across C) v)+pull 1 (py A B) (pull 1 (upward C) v)=v := by
  have h := split_homology C ℂ
  rw [←LinearMap.comp_apply,←LinearMap.comp_apply,←DeligneExceptional.pull_comp,←DeligneExceptional.pull_comp]
  apply LinearMap.ext
  intro x
  change v (push ℂ _ x)+v (push ℂ _ x)=v x
  exact (map_add v _ _).symm.trans (congrArg v (LinearMap.congr_fun h x))


end SharpPeriods.CurveProducts
