module

public import PeriodHypercover.Spaces

@[expose] public section

/-!
# Finite products with pointwise complex topology
-/

noncomputable section

open Set Filter Function
open scoped Classical Topology

namespace SharpPeriods.Hypercover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry Schemes

open Schemes FiniteSpace


structure Box {I : Type} (X : I → FiniteSpace) where
  base : FiniteSpace
  get : ∀ i, base.obj ⟶ (X i).obj
  lift : ∀ {A}, (∀ i, A ⟶ (X i).obj) → (A ⟶ base.obj)
  read : ∀ {A} (f : ∀ i, A ⟶ (X i).obj) (i : I), lift f ≫ get i = f i
  ext' : ∀ {A} (f g : A ⟶ base.obj), (∀ i, f ≫ get i = g ≫ get i) → f = g
  cont : ∀ {W : Type} [TopologicalSpace W] (z : W → Point base.obj),
    (∀ i, Continuous (along (get i) ∘ z)) → Continuous z

namespace Box

def nil (X : Fin 0 → FiniteSpace) : Box X where
  base := FiniteSpace.unit
  get i := i.elim0
  lift _ := endMap _
  read _ i := i.elim0
  ext' f g _ := Subsingleton.elim f g
  cont z _ := by
    have : z = fun _ => endMap (affine ℂ) := funext fun _ => Subsingleton.elim _ _
    rw [this]; exact continuous_const

variable {n : ℕ} (X : Fin (n+1) → FiniteSpace) (B : Box (fun i : Fin n => X i.succ))

def cons : Box X := by
  let a := endMap (X 0).obj
  let b := endMap B.base.obj
  let p := pr₁ a b
  let q := pr₂ a b
  let G : ∀ i, pull a b ⟶ (X i).obj := Fin.cons p (fun i => q ≫ B.get i)
  refine { base := FiniteSpace.product (X 0) B.base
           get := G
           lift := fun f => join a b (f 0) (B.lift (fun i => f i.succ)) (Subsingleton.elim _ _)
           read := ?_
           ext' := ?_
           cont := ?_ }
  · intro A f i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact join_fst ..
    · change _ ≫ (q ≫ B.get j) = _
      rw [← Category.assoc,show q = pr₂ a b from rfl,join_snd, B.read]
  · intro A f g h
    change A ⟶ pull a b at f g
    refine pull_ext a b (h 0) (B.ext' _ _ fun i => ?_)
    rw [Category.assoc, Category.assoc]
    exact h i.succ
  · intro W _ z h
    change W → Point (pull a b) at z
    refine initial a b z (h 0) (B.cont _ fun i => ?_)
    rw [← comp_assoc,← along_comp]
    exact h i.succ

theorem fin (m : ℕ) (Y : Fin m → FiniteSpace) : Nonempty (Box Y) := by
  induction m with
  | zero => exact ⟨nil Y⟩
  | succ m ih => exact ⟨cons Y (ih _).some⟩

end Box

end SharpPeriods.Hypercover
