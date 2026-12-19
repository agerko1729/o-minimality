module

public import PeriodSchemes.Atlas
public import PeriodSphere.Rings

@[expose] public section

/-!
# One affine open and an arbitrary closed subscheme
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.AlgSphere

open Set DeRham
open scoped Classical

open Schemes CategoryTheory AlgebraicGeometry

namespace Single

variable (R : Type) [CommRing R] [Algebra ℂ R]

def chart : Chart (affine R) where
  ring := CommRingCat.of R
  enter := 𝟙 _
  opened := inferInstanceAs (IsOpenImmersion (𝟙 (affine R).left))

theorem full (x : (affine R).left) : x ∈ (chart R).support := ⟨x,rfl⟩

def fullCover : Cover (affine R) 1 where
  chart _ := chart R
  covers x := ⟨0,full R x⟩

theorem sectionAt (i : Cech.Index 1) (x : (affine R).left) : x ∈ (fullCover R).sectionAt (names i) :=
  ((fullCover R).mem_section _ _).mpr (fun _ _ => full R x)

variable {R} (I : Ideal R)

instance : IsClosedImmersion (cut I).left :=
  IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom (Ideal.Quotient.mk I)) Ideal.Quotient.mk_surjective

def regions [Algebra.FiniteType ℂ R] : Regions (fullCover R) (cut I) :=
  letI : LocallyOfFiniteType (affine R).hom :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType) (φ := CommRingCat.ofHom (algebraMap ℂ R))).mpr
      (RingHom.finiteType_algebraMap.mpr inferInstance)
  (fullCover R).regions _

def ideal (i : Cech.Index 1) : Ideal R := if relative i then I else ⊥

omit [Algebra ℂ R] in
theorem ideal_mono {i j : Cech.Index 1} (h : AlgebraicPairs.Le i j) : ideal I i ≤ ideal I j := by
  by_cases hi : relative i
  · simp only [ideal,ite_eq_left hi,ite_eq_left (show relative j from h hi),le_refl]
  · simp only [ideal,ite_eq_right hi,bot_le]

variable (K : Type) [CommRing K] [Algebra ℂ K] [Algebra K R] [IsScalarTower ℂ K R]

def toBase : affine R ⟶ affine K := specMap (IsScalarTower.toAlgHom ℂ K R)

def diagram : AlgebraicPairs.Covering 1 K where
  ring _ := R
  ideal := ideal I
  restrict _ _ _ := AlgHom.id _ _
  id _ := rfl
  comp _ _ _ _ _ := rfl
  along _ _ h := ideal_mono I h

instance complex (i) : Algebra ℂ ((diagram I K).ring i) := inferInstanceAs (Algebra ℂ R)
instance tower (i) : IsScalarTower ℂ K ((diagram I K).ring i) := inferInstanceAs (IsScalarTower ℂ K R)
instance finite [Algebra.FiniteType K R] (i) : Algebra.FiniteType K ((diagram I K).ring i) :=
  inferInstanceAs (Algebra.FiniteType K R)
instance smooth [Algebra.FormallySmooth K R] (i) : Algebra.FormallySmooth K ((diagram I K).ring i) :=
  inferInstanceAs (Algebra.FormallySmooth K R)

end Single
end SharpPeriods.AlgSphere
