module

public import PeriodDerivedImage.Positive
public import Mathlib.CategoryTheory.Sites.Adjunction
public import PeriodRelativeBettiScalar.Chains

@[expose] public section

/-!
# Exact restriction and extension of scalars on sheaves
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Rational

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

abbrev ModQ := ModuleCat.{0} ℚ
abbrev ModC := ModuleCat.{0} ℂ

abbrev res : ModC ⥤ ModQ := ModuleCat.restrictScalars (algebraMap ℚ ℂ)
abbrev exc : ModQ ⥤ ModC := ModuleCat.extendScalars (algebraMap ℚ ℂ)
abbrev scalarAdj : exc ⊣ res := ModuleCat.extendRestrictScalarsAdj (algebraMap ℚ ℂ)

instance : PreservesFiniteLimits exc :=
  ModuleCat.preservesFiniteLimits_extendScalars_of_flat (RingHom.flat_algebraMap_iff.mpr inferInstance)

variable (X : TopCat.{0})

abbrev Sh := TopCat.Sheaf ModQ X
abbrev Psh := TopCat.Presheaf ModQ X
abbrev J := Opens.grothendieckTopology X
abbrev sheaf := presheafToSheaf (J X) ModQ
abbrev inc := sheafToPresheaf (J X) ModQ
abbrev preRes := (Functor.whiskeringRight (Opens X)ᵒᵖ _ _).obj res
abbrev preExc := (Functor.whiskeringRight (Opens X)ᵒᵖ _ _).obj exc
abbrev forget := sheafCompose (J X) res
abbrev complexify := CategoryTheory.Sheaf.composeAndSheafify (J X) exc

def adjunction : complexify X ⊣ forget X := CategoryTheory.Sheaf.adjunction (J X) scalarAdj

instance : (forget X).Additive := ⟨rfl⟩
instance : PreservesFiniteLimits (forget X) := inferInstance
instance : PreservesFiniteColimits (forget X) := by
  let t := Functor.isoWhiskerLeft (forget X) (asIso (sheafificationAdjunction (J X) ModQ).counit)
  let e : CategoryTheory.Sheaf.composeAndSheafify (J X) res ≅ forget X := t
  exact preservesFiniteColimits_of_natIso e
instance : PreservesFiniteLimits (complexify X) := by
  have : PreservesFiniteLimits (preExc X) := ⟨fun _ _ _ => inferInstance⟩
  exact inferInstanceAs (PreservesFiniteLimits (inc X ⋙ preExc X ⋙ presheafToSheaf (J X) ModC))
instance : PreservesFiniteColimits (complexify X) := inferInstance

def commute : preRes X ⋙ sheaf X ≅ presheafToSheaf (J X) ModC ⋙ forget X :=
  asIso (sheafComposeNatTrans (J X) res (sheafificationAdjunction (J X) ModC) (sheafificationAdjunction (J X) ModQ))

theorem injective (I : DerivedImage.Sh X) [h : Injective I] : Injective ((forget X).obj I) :=
  (adjunction X).map_injective I h

end SharpPeriods.RelativeBetti.Rational
