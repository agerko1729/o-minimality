module

public import PeriodCurveProducts.Relative

@[expose] public section

/-!
# Returning paths on slices generate relative degree one over every coefficient ring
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
abbrev Between (A:Set X) := {p:Arc X // Returns (pair A) p}
abbrev across : pair A⟶pair (A×ˢB) := move C.first (fun _ h => ⟨h,C.right ⟨_,h⟩⟩)
abbrev upward : pair B⟶pair (A×ˢB) := move C.second (fun _ h => ⟨C.left ⟨_,h⟩,h⟩)
abbrev px (A:Set X) (B:Set Y) : pair (A×ˢB)⟶pair A := move ContinuousMap.fst (fun _ h => h.1)
abbrev py (A:Set X) (B:Set Y) : pair (A×ˢB)⟶pair B := move ContinuousMap.snd (fun _ h => h.2)
def arcs : Between A ⊕ Between B → Arc (X×Y)
  | .inl p => row p.val C.y
  | .inr q => col C.x q.val

theorem returns (z:Between A ⊕ Between B) : Returns (pair (A×ˢB)) (arcs C z) := by
  cases z with
  | inl p => exact p.prop.image (across C)
  | inr q => exact q.prop.image (upward C)

variable (R:Type) [CommRing R]
theorem spans [PathConnectedSpace X] [PathConnectedSpace Y] :
    Submodule.span R (range fun j => path (pair (A×ˢB)) R (arcs C j) (returns C j))=⊤ := by
  apply PathHomology.generate
  intro G _ u h s
  rw [mark]
  exact combine C h (fun p a => s (.inl ⟨p,a⟩)) (fun q b => s (.inr ⟨q,b⟩))

theorem constant (T:TopPair.{0}) (x:T.right) :
    path T R (ContinuousMap.const unitInterval x) (.inl rfl)=0 := by
  apply (PathHomology.zero _ _ _).mpr
  let g := ContinuousMap.const (Cycles.Chains.Delta 2) x
  refine ⟨PathHomology.tri T R g,?_⟩
  rw [PathHomology.border_triangle]
  have b : ∀i,PathCocycles.side g i=ContinuousMap.const unitInterval x := fun _ => rfl
  rw [b,b,b,sub_self,zero_add]
  rfl


end SharpPeriods.CurveProducts
