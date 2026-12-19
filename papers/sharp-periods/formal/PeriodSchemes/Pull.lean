module

public import PeriodSchemes.Closed

@[expose] public section

/-!
# Base change of the complex schemes and their points
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Schemes

open Set CategoryTheory AlgebraicGeometry
open scoped Classical

open CategoryTheory.Limits

variable {X Z S T : Space} (p : X ⟶ S) (u : T ⟶ S)

abbrev pull : Space := Over.mk (pullback.snd p.left u.left ≫ T.hom)

def pr₁ : pull p u ⟶ X := Over.homMk (pullback.fst p.left u.left) (by
  change _ ≫ X.hom = pullback.snd p.left u.left ≫ T.hom
  rw [← p.w,← Category.assoc,pullback.condition,Category.assoc,u.w])

def pr₂ : pull p u ⟶ T := Over.homMk (pullback.snd p.left u.left) rfl

theorem square : pr₁ p u ≫ p = pr₂ p u ≫ u := Over.OverMorphism.ext pullback.condition

def join (x : Z ⟶ X) (y : Z ⟶ T) (h : x ≫ p = y ≫ u) : Z ⟶ pull p u :=
  Over.homMk (pullback.lift x.left y.left (congrArg Over.Hom.left h)) (by
    change _ ≫ (pullback.snd p.left u.left ≫ T.hom) = Z.hom
    rw [← Category.assoc,pullback.lift_snd,y.w])

@[simp] theorem join_fst (x : Z ⟶ X) (y : Z ⟶ T) (h : x ≫ p = y ≫ u) :
    join p u x y h ≫ pr₁ p u = x :=
  Over.OverMorphism.ext (pullback.lift_fst _ _ _)

@[simp] theorem join_snd (x : Z ⟶ X) (y : Z ⟶ T) (h : x ≫ p = y ≫ u) :
    join p u x y h ≫ pr₂ p u = y :=
  Over.OverMorphism.ext (pullback.lift_snd _ _ _)

theorem pull_ext {x y : Z ⟶ pull p u} (h : x ≫ pr₁ p u = y ≫ pr₁ p u)
    (k : x ≫ pr₂ p u = y ≫ pr₂ p u) : x = y :=
  Over.OverMorphism.ext (pullback.hom_ext (congrArg Over.Hom.left h) (congrArg Over.Hom.left k))

theorem square_apply (z : Point (pull p u)) :
    along p (along (pr₁ p u) z) = along u (along (pr₂ p u) z) := by
  unfold along
  rw [Category.assoc,square,Category.assoc]

theorem pull_range : range (along (pr₁ p u)) = along p ⁻¹' range (along u) := by
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨_,(square_apply _ _ _).symm⟩
  rintro ⟨z,hz⟩
  exact ⟨join p u x z hz.symm,join_fst _ _ _ _ _⟩
end SharpPeriods.Schemes
