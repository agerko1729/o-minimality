module

public import PeriodRelativeBettiPerverse.Concentrated

@[expose] public section

/-!
# Cohomology in the heart of the translated t-structure
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Perverse

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated CategoryTheory.Pretriangulated

variable {B : Type*} [Category* B] [Preadditive B] [HasZeroObject B] [HasShift B ℤ]
  [∀ (n : ℤ), (shiftFunctor B n).Additive] [Pretriangulated B] (s : TStructure B) (n : ℤ)

/-- Take the slice between the two t-truncations and translate it
to degree zero. -/
abbrev slice := s.truncGELE n n ⋙ shiftFunctor B n

variable [IsTriangulated B]

theorem heart_mem (X : B) : s.heart ((slice s n).obj X) := by
  let Y := (s.truncGELE n n).obj X
  have : s.IsLE Y n := inferInstanceAs (s.IsLE ((s.truncGELE n n).obj X) n)
  have : s.IsGE Y n := inferInstanceAs (s.IsGE ((s.truncGELE n n).obj X) n)
  exact ⟨(s.isLE_shift Y n n 0).le,(s.isGE_shift Y n n 0).ge⟩

def cohom : B ⥤ s.heart.FullSubcategory := s.heart.lift (slice s n) (heart_mem s n)

variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]
  {s n} {d : ℤ} {j : B ⥤ DerivedCategory A} [j.CommShift ℤ] [j.IsTriangulated]
  (b : Bounds d s j)

def Bounds.cohom (n : ℤ) : (cohom s n ⋙ s.heart.ι) ⋙ j ≅
    (j ⋙ H A (n-d)) ⋙ single A (-d) :=
  Functor.isoWhiskerRight (ObjectProperty.liftCompιIso _ _ _) j ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (j.commShiftIso n) ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (b.slice n) _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ ((DerivedCategory.singleFunctors A).shiftIso n (-d) (n-d) (by omega))

theorem uniformBounds (A : Type*) [Category* A] [Abelian A] [HasDerivedCategory A] (d : ℤ) :
    Bounds d (uniform d A) (𝟭 _) := ⟨fun _ _ h => h,fun _ _ h => h⟩

def shiftSingle (A : Type*) [Category* A] [Abelian A] [HasDerivedCategory A] (d : ℤ) :
    single A 0 ⋙ shiftFunctor (DerivedCategory A) d ≅ single A (-d) :=
  (DerivedCategory.singleFunctors A).shiftIso d (-d) 0 (by omega)

/-- The actual t-cohomology in degree `k+d` is ordinary degree
`k` cohomology shifted by `d`. -/
def formula (A : Type*) [Category* A] [Abelian A] [HasDerivedCategory A] (d k : ℤ) :
    cohom (uniform d A) (k+d) ⋙ (uniform d A).heart.ι ≅
      H A k ⋙ (single A 0 ⋙ shiftFunctor (DerivedCategory A) d) := by
  have e := (uniformBounds A d).cohom (k+d)
  rw [add_sub_cancel_right] at e
  exact (Functor.rightUnitor _).symm ≪≫ e ≪≫ Functor.isoWhiskerRight (Functor.leftUnitor _) _ ≪≫
    Functor.isoWhiskerLeft _ (shiftSingle A d).symm

end SharpPeriods.RelativeBetti.Perverse
