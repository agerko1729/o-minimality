module

public import PeriodSmoothCover.Sum
public import PeriodHypercover.Degenerate

@[expose] public section

/-!
# Adjoining finitely many copies of a scheme
-/

noncomputable section

open Set Filter Function
open scoped Classical Topology

namespace SharpPeriods.Hypercover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry Schemes

open Schemes FiniteSpace


namespace Attach

variable (X A : Space) (I : Type)

abbrev parts : Option I → Space := fun i => Option.elim i X (fun _ => A)
abbrev sum := SmoothCover.disjoint (parts X A I)

def old : X ⟶ sum X A I := SmoothCover.inj (parts X A I) none
def cell (i : I) : A ⟶ sum X A I := SmoothCover.inj (parts X A I) (some i)

variable {X A I} {B : Space}

def components (f : X ⟶ B) (g : I → (A ⟶ B)) : ∀ i, parts X A I i ⟶ B :=
  fun i => Option.casesOn i f g

def out (f : X ⟶ B) (g : I → (A ⟶ B)) : sum X A I ⟶ B :=
  SmoothCover.desc _ (components f g)

@[simp] theorem old_out (f : X ⟶ B) (g : I → (A ⟶ B)) :
    old X A I ≫ out f g = f := SmoothCover.inj_desc _ (components f g) none

@[simp] theorem cell_out (f : X ⟶ B) (g : I → (A ⟶ B)) (i : I) :
    cell X A I i ≫ out f g = g i := SmoothCover.inj_desc _ (components f g) (some i)

theorem ext {f g : sum X A I ⟶ B} (h : old X A I ≫ f = old X A I ≫ g)
    (l : ∀ i, cell X A I i ≫ f = cell X A I i ≫ g) : f = g :=
  SmoothCover.hom_ext _ _ _ fun i => Option.casesOn i h l

variable (X A I)

instance [IsEmpty I] : IsIso (old X A I) := by
  let b := out (𝟙 X) (isEmptyElim : I → (A ⟶ X))
  refine ⟨⟨b,old_out ..,ext ?_ isEmptyElim⟩⟩
  simp [b,← Category.assoc]

instance [Smooth X.hom] [Smooth A.hom] : Smooth (sum X A I).hom := by
  have : ∀ i : Option I, Smooth (parts X A I i).hom := by
    rintro (_|i)
    · exact ‹Smooth X.hom›
    · exact ‹Smooth A.hom›
  infer_instance

instance [Finite I] [IsAffine X.left] [IsAffine A.left] : IsAffine (sum X A I).left := by
  have : ∀ i : Option I, IsAffine (parts X A I i).left := by
    rintro (_|i)
    · exact ‹IsAffine X.left›
    · exact ‹IsAffine A.left›
  infer_instance

end Attach

end SharpPeriods.Hypercover
