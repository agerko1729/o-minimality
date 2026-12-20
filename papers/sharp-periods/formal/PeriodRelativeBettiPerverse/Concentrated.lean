module

public import PeriodRelativeBettiPerverse.Triangles
public import Mathlib.CategoryTheory.EssentialImage

@[expose] public section

/-!
# Recovering concentrated derived objects functorially from their sole cohomology
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Perverse

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated CategoryTheory.Pretriangulated

variable {A B : Type*} [Category* A] [Abelian A] [HasDerivedCategory A] [Category* B]
  (K : B ⥤ DerivedCategory A) (r : ℤ)

def concentrated (h : ∀ X, (K.obj X).IsLE r ∧ (K.obj X).IsGE r) :
    K ≅ (K ⋙ H A r) ⋙ single A r := by
  let S := single A r
  have hr : ∀ X, S.essImage (K.obj X) := by
    intro X
    have := (h X).1
    have := (h X).2
    obtain ⟨V,⟨e⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE (K.obj X) r
    exact ⟨V,⟨e.symm⟩⟩
  let L := Functor.essImage.liftFunctor K S hr
  let e := Functor.essImage.liftFunctorCompIso K S hr
  let f : K ⋙ H A r ≅ L := Functor.isoWhiskerRight e.symm (H A r) ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft L (DerivedCategory.singleFunctorCompHomologyFunctorIso A r) ≪≫
    Functor.rightUnitor L
  exact e.symm ≪≫ Functor.isoWhiskerRight f.symm _

variable [Preadditive B] [HasZeroObject B] [HasShift B ℤ]
  [∀ (n : ℤ), (shiftFunctor B n).Additive] [Pretriangulated B]
  {d : ℤ} {s : TStructure B} {j : B ⥤ DerivedCategory A} [j.CommShift ℤ] [j.IsTriangulated]
  (b : Bounds d s j) (n k : ℤ)

def Bounds.lower (hk : k ≤ n-d) : s.truncLE n ⋙ (j ⋙ H A k) ≅ j ⋙ H A k :=
  NatIso.ofComponents (fun X => @asIso _ _ _ _ _ (b.below n X k hk))
    (fun {_ _} f => (Functor.whiskerRight (s.truncLEι n) (j ⋙ H A k)).naturality f)

def Bounds.upper (hk : n-d ≤ k) : j ⋙ H A k ≅ s.truncGE n ⋙ (j ⋙ H A k) :=
  NatIso.ofComponents (fun X => @asIso _ _ _ _ _ (b.above n X k hk))
    (fun {_ _} f => (Functor.whiskerRight (s.truncGEπ n) (j ⋙ H A k)).naturality f)

def Bounds.sliceH : (s.truncGELE n n ⋙ j) ⋙ H A (n-d) ≅ j ⋙ H A (n-d) :=
  Functor.associator _ _ _ ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (b.upper n _ le_rfl).symm ≪≫ b.lower n _ le_rfl

def Bounds.slice [IsTriangulated B] : s.truncGELE n n ⋙ j ≅ (j ⋙ H A (n-d)) ⋙ single A (n-d) := by
  let F := s.truncGELE n n ⋙ j
  have h (X : B) : (F.obj X).IsLE (n-d) ∧ (F.obj X).IsGE (n-d) := by
    let V := (s.truncGELE n n).obj X
    have : s.IsLE V n := inferInstanceAs (s.IsLE ((s.truncGELE n n).obj X) n)
    have : s.IsGE V n := inferInstanceAs (s.IsGE ((s.truncGELE n n).obj X) n)
    exact ⟨(le_iff d A (j.obj V) n).mp (b.le V n inferInstance),
      (ge_iff d A (j.obj V) n).mp (b.ge V n inferInstance)⟩
  exact concentrated F _ h ≪≫ Functor.isoWhiskerRight (b.sliceH n) _

end SharpPeriods.RelativeBetti.Perverse
