module

public import PeriodSchemes
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

@[expose] public section

/-!
# Finite disjoint unions over the complex numbers
-/

noncomputable section

open Set Filter Function MvPolynomial
open scoped Classical Topology SharpPeriods.AffineRings

namespace SharpPeriods.SmoothCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry Schemes
variable {I : Type} (X : I → Schemes.Space)

def disjoint : Schemes.Space := Over.mk (Sigma.desc fun i => (X i).hom)

def inj (i : I) : X i ⟶ disjoint X := Over.homMk (Sigma.ι (fun j => (X j).left) i)
  (Sigma.ι_comp_desc _ i)

def desc {B : Schemes.Space} (f : ∀ i, X i ⟶ B) : disjoint X ⟶ B :=
  Over.homMk (Sigma.desc fun i => (f i).left) (by
    apply Sigma.hom_ext
    intro i
    simp [disjoint])

@[simp] theorem inj_desc {B : Schemes.Space} (f : ∀ i, X i ⟶ B) (i : I) :
    inj X i ≫ desc X f = f i :=
  Over.OverMorphism.ext (Sigma.ι_comp_desc _ i)

theorem hom_ext {B : Schemes.Space} (f g : disjoint X ⟶ B)
    (h : ∀ i, inj X i ≫ f = inj X i ≫ g) : f = g :=
  Over.OverMorphism.ext (Sigma.hom_ext _ _ fun i => congrArg Over.Hom.left (h i))

instance [∀ i, Smooth (X i).hom] : Smooth (disjoint X).hom := by
  have := HasRingHomProperty.instIsZariskiLocalAtSource (P := @Smooth.{0}) (Q := RingHom.Smooth)
  exact IsZariskiLocalAtSource.sigmaDesc (P := @Smooth) fun _ => inferInstance

instance [Finite I] [∀ i, IsAffine (X i).left] : IsAffine (disjoint X).left :=
  inferInstanceAs (IsAffine (∐ fun i => (X i).left))

end SharpPeriods.SmoothCover
