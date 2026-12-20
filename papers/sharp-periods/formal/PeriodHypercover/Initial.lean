module

public import PeriodHypercover.Stages

@[expose] public section

/-!
# The augmented diagram before adding positive-degree terms
-/

noncomputable section

open Set Filter Function
open scoped Classical Topology

namespace SharpPeriods.Hypercover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry Schemes

open Schemes FiniteSpace


open Truncated
namespace Initial

abbrev voids : Fin 0 → Space := Fin.elim0
abbrev void := SmoothCover.disjoint voids

def emptyMap (A : Space) : void ⟶ A := SmoothCover.desc _ fun i => i.elim0

instance (A : Space) : Subsingleton (void ⟶ A) :=
  ⟨fun f g => SmoothCover.hom_ext _ f g fun i => i.elim0⟩

instance : Smooth void.hom := by
  have : ∀ i, Smooth (voids i).hom := fun i => i.elim0
  infer_instance

instance : IsAffine void.left := by
  have : ∀ i, IsAffine (voids i).left := fun i => i.elim0
  infer_instance

variable (X : Space) (N : ℕ)

abbrev space : ℕ → Space
  | 0 => X
  | _+1 => void

def atMap : ∀ {m n}, Arrow m n → (space X n ⟶ space X m)
  | 0, 0, _ => 𝟙 X
  | _+1, 0, f => (f 0).elim0
  | _, _+1, _ => emptyMap _

def diagram : Truncated N where
  X := space X
  map _ _ := atMap X
  id' {n} _ := by
    cases n
    · rfl
    · exact Subsingleton.elim (α := void ⟶ void) _ _
  comp' {l m n} _ _ _ f g := by
    cases n
    · cases m
      · cases l
        · exact (Category.id_comp (𝟙 X)).symm
        · exact (f 0).elim0
      · exact (g 0).elim0
    · exact Subsingleton.elim (α := void ⟶ space X l) _ _

def stage : Stage X N 0 where
  D := diagram X N
  base := Iso.refl _
  terms := {
    affine := by rintro (_|j) hj _; exacts [False.elim (lt_irrefl _ hj), inferInstanceAs (IsAffine void.left)]
    smooth := by rintro (_|j) hj _; exacts [False.elim (lt_irrefl _ hj), inferInstanceAs (Smooth void.hom)] }
  through := fun j hj => (Nat.not_lt_zero j hj).elim

variable {X N} {Y : Space} (f : Y ⟶ X)

def term : ∀ j, space Y j ⟶ space X j
  | 0 => f
  | _+1 => 𝟙 void

def hom : Hom (diagram Y N) (diagram X N) where
  app j _ := term f j
  natural {m n} _ _ g := by
    cases n
    · cases m
      · exact (Category.id_comp f).trans (Category.comp_id f).symm
      · exact (g 0).elim0
    · exact Subsingleton.elim (α := void ⟶ space X m) _ _

end Initial

end SharpPeriods.Hypercover
