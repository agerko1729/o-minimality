module

public import PeriodHypercover.Spaces

@[expose] public section

/-!
# Equalizers with induced complex topology
-/

noncomputable section

open Set Filter Function
open scoped Classical Topology

namespace SharpPeriods.Hypercover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry Schemes

open Schemes FiniteSpace


structure Equation {X Y : FiniteSpace} (f g : X.obj ⟶ Y.obj) where
  base : FiniteSpace
  inc : base.obj ⟶ X.obj
  agree : inc ≫ f = inc ≫ g
  lift : ∀ {A} (a : A ⟶ X.obj), a ≫ f = a ≫ g → (A ⟶ base.obj)
  read : ∀ {A} (a : A ⟶ X.obj) (h : a ≫ f = a ≫ g), lift a h ≫ inc = a
  ext' : ∀ {A} (a b : A ⟶ base.obj), a ≫ inc = b ≫ inc → a = b
  cont : ∀ {W : Type} [TopologicalSpace W] (z : W → Point base.obj),
    Continuous (along inc ∘ z) → Continuous z

namespace Equation

variable {X Y : FiniteSpace} (f g : X.obj ⟶ Y.obj)

def make : Equation f g := by
  let u := endMap Y.obj
  let a := join u u f g (Subsingleton.elim _ _)
  let b := join u u (𝟙 _) (𝟙 _) rfl
  have e : pr₁ a b ≫ f = pr₂ a b := by
    have := congrArg (· ≫ pr₁ u u) (square a b)
    simpa only [Category.assoc,a,b,join_fst,Category.comp_id] using this
  have d : pr₁ a b ≫ g = pr₂ a b := by
    have := congrArg (· ≫ pr₂ u u) (square a b)
    simpa only [Category.assoc,a,b,join_snd,Category.comp_id] using this
  have w {A} (x : A ⟶ X.obj) (h : x ≫ f = x ≫ g) : x ≫ a = (x ≫ f) ≫ b := by
    apply pull_ext u u
    · simp [a,b]
    · simp [a,b,h]
  refine { base := fiber (X := X) (Y := Y) (Z := FiniteSpace.product Y Y) a b
           inc := pr₁ a b
           agree := e.trans d.symm
           lift := fun x h => join a b x (x ≫ f) (w x h)
           read := fun _ _ => join_fst ..
           ext' := ?_
           cont := ?_ }
  · intro A c l h
    change A ⟶ pull a b at c l
    refine pull_ext a b h ?_
    rw [← e,← Category.assoc,← Category.assoc]
    exact congrArg (· ≫ f) h
  · intro W _ z h
    change W → Point (pull a b) at z
    refine initial a b z h ?_
    rw [← e,along_comp,comp_assoc]
    exact (continuous_along f).comp h

end Equation

end SharpPeriods.Hypercover
