module

public import PeriodCurveClosures.Generic

@[expose] public section

/-!
# Algebraic closed subsets of dimension at most one
-/

noncomputable section

namespace SharpPeriods.CurveClosures

open Set Function CategoryTheory AlgebraicGeometry Schemes
open TopologicalSpace (Closeds)
open DeligneClosedSupports (source inclusion support)
open DeligneCurveDimension (Small)
open DeligneDimensionOne (degree)
open scoped Schemes Classical Topology
set_option autoImplicit false

open TopologicalSpace
variable {X : Space}
def Narrow (S : Set X.left) := ∀A:Set X.left,IsIrreducible A → A⊆S →
  ∀B:Set X.left,IsClosed B → ¬A⊆B → (A∩B).Finite

theorem empty : Narrow (X:=X) ∅ := fun _ a h => (h a.1.choose_spec).elim

theorem union {A B:Set X.left} (a:IsClosed A) (b:IsClosed B) (s:Narrow A) (t:Narrow B) : Narrow (A∪B) := by
  intro U u h
  rcases isPreirreducible_iff_isClosed_union_isClosed.mp u.2 A B a b h with w|w
  · exact s U u w
  exact t U u w

theorem finite_union {ι:Type*} (F : ι → Set X.left) (V:Finset ι)
    (a:∀i∈V,IsClosed (F i)) (s:∀i∈V,Narrow (F i)) : Narrow (⋃i∈V,F i) := by
  induction V using Finset.induction_on with
  | empty => simpa using empty (X:=X)
  | @insert i V _ u =>
    have h := fun j w => a j (Finset.mem_insert_of_mem w)
    rw [Finset.set_biUnion_insert]
    exact union (a _ (Finset.mem_insert_self ..)) (isClosed_biUnion_finset h)
      (s _ (Finset.mem_insert_self ..)) (u h (fun j w => s j (Finset.mem_insert_of_mem w)))

theorem small [LocallyOfFiniteType X.hom] (S:Closeds X.left) (s:Narrow (X:=X) S) : Small (source S) := by
  let f := (inclusion S).left
  refine Order.krullDim_le_one_iff.mpr (fun (u:IrreducibleCloseds (source S).left) => ?_)
  by_cases w:IsMax u
  · exact .inr w
  left
  obtain ⟨v,h⟩ := not_isMax_iff.mp w
  have t := f.isClosedEmbedding
  have c : f '' (v:Set (source S).left)⊆S := (image_subset_range _ _).trans (support S).subset
  have n : ¬f '' (v:Set (source S).left)⊆f '' (u:Set (source S).left) :=
    fun a => h.not_ge (fun x hx => by
      obtain ⟨y,hy,r⟩ := a ⟨x,hx,rfl⟩
      exact t.injective r ▸ hy)
  have r := s _ (v.isIrreducible.image _ f.continuous.continuousOn) c _ (t.isClosedMap _ u.isClosed) n
  rw [inter_eq_right.mpr (image_mono h.le)] at r
  exact DeligneDimensionBound.smallest u (r.of_finite_image t.injective.injOn)


end SharpPeriods.CurveClosures
