module

public import PeriodRelativeBettiBaseChange.Modules
public import PeriodRelativeBettiBaseChange.Resolutions
public import PeriodRelativeBettiBaseChange.Arrow

@[expose] public section

/-!
# Analytic inverse image and scalar extension commute
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.BaseChange

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicGeometry LongExact Schemes HomologicalComplex
open scoped Schemes
attribute [local instance] HasDerivedCategory.standard

namespace Transfer
variable {X Y : TopCat.{0}} (f : X ⟶ Y)

abbrev SComp (X : TopCat.{0}) := CategoryTheory.Sheaf (Rational.J X) Rational.ModC
abbrev retC : SComp Y ⥤ SComp X := Modules.back ℂ f
instance : (retC f).Additive := Modules.additive ℂ f
instance : PreservesFiniteLimits (retC f) := Modules.left_exact ℂ f
instance : PreservesFiniteColimits (retC f) := inferInstanceAs (PreservesFiniteColimits (Modules.back ℂ f))

abbrev postQ : SObj X ⥤ SObj Y := TopCat.Sheaf.pushforward Rational.ModQ f
abbrev postC : SComp X ⥤ SComp Y := TopCat.Sheaf.pushforward Rational.ModC f

def scalar : Rational.complexify Y ⋙ retC f ≅ ret f ⋙ Rational.complexify X := by
  let e : ret f ⊣ postQ f := TopCat.Sheaf.pullbackPushforwardAdjunction _ f
  let c : retC f ⊣ postC f := TopCat.Sheaf.pullbackPushforwardAdjunction _ f
  exact ((Rational.adjunction Y).comp c).leftAdjointUniq (e.comp (Rational.adjunction X))

def coeffChain (K : CochainComplex (SObj Y) ℕ) :
    (Snake.lifted (retC f)).obj ((Rational.complexN Y).obj K) ≅
      (Rational.complexN X).obj ((Snake.lifted (ret f)).obj K) :=
  HomologicalComplex.Hom.isoOfComponents (fun n => (scalar f).app (K.X n))
    (fun _ _ _ => ((scalar f).hom.naturality _).symm)

def coeffDerived {A : DerivedCategory.Plus (SObj Y)} {K : CochainComplex (SObj Y) ℕ} (e : A ≅ Lift.send K) :
    (Lift.through (retC f)).obj ((Rational.scalarExtension Y).obj A) ≅
      (Rational.scalarExtension X).obj ((Lift.through (ret f)).obj A) :=
  (Lift.through (retC f)).mapIso ((Rational.scalarExtension Y).mapIso e ≪≫ Rational.scalarPositive _ K) ≪≫
    Lift.positive _ _ ≪≫ Lift.iso (coeffChain f K) ≪≫ (Rational.scalarPositive X _).symm ≪≫
      (Rational.scalarExtension X).mapIso (Lift.first (ret f) e).symm

end Transfer

end SharpPeriods.RelativeBetti.BaseChange
