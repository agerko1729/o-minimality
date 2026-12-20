module

public import PeriodRelativeBettiBaseChange.Arrow
public import PeriodRelativeBettiPerverse.Higher

@[expose] public section

/-!
# The same comparison with Mathlib’s exact functor on the full derived category
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.BaseChange

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits HomologicalComplex ComplexShape
open LongExact.Snake

namespace Lift
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {A : DerivedCategory.Plus C} {K : CochainComplex C ℕ} (e : A ≅ send K)

def present : A.obj ≅ DerivedCategory.Q.obj (K.extend embeddingUpNat) :=
  DerivedCategory.Plus.ι.mapIso e ≪≫ (DerivedCategory.Plus.QCompιIso _).app (Rational.positive K)

def full : F.mapDerivedCategory.obj A.obj ≅ ((through F).obj A).obj :=
  F.mapDerivedCategory.mapIso (present e) ≪≫ F.mapDerivedCategoryFactors.app (K.extend embeddingUpNat) ≪≫
    DerivedCategory.Q.mapIso (Rational.pushPositive F K) ≪≫ (present (first F e)).symm

end Lift

attribute [local instance] HasDerivedCategory.standard

namespace PerverseLift

open Perverse
variable {K : Type} [Field K] {T : TopCat.{0}} {X Y : D K T} {n : ℕ}

theorem carry (e : X ≅ Y) (h : Perverse.Range Y n) : Perverse.Range X n := by
  refine ⟨(DerivedCategory.isGE_iff _ _).mpr fun k hk => ?_,
    (DerivedCategory.isLE_iff _ _).mpr fun k hk => ?_,(smooth K T).prop_of_iso e.symm h.2.2⟩
  · exact ((DerivedCategory.isGE_iff _ _).mp h.1 k hk).of_iso ((DerivedCategory.homologyFunctor _ k).mapIso e)
  exact ((DerivedCategory.isLE_iff _ _).mp h.2.1 k hk).of_iso ((DerivedCategory.homologyFunctor _ k).mapIso e)

def lift (e : X ≅ Y) (h : Perverse.Range Y n) (d k : ℤ) : (carry e h).image d k ≅ h.image d k :=
  (Hperv K T d k ⋙ embed K T d).mapIso (ObjectProperty.isoMk _ e)

end PerverseLift

end SharpPeriods.RelativeBetti.BaseChange
