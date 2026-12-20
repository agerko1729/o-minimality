module

public import PeriodRelativeBettiCoefficients.Degree

@[expose] public section

/-!
# Commutation of exact scalar extension with cohomology in the derived category
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Coefficients

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits HomologicalComplex ComplexShape
open Rational (sh scalarExtension scalarExtensionIso complexify)
attribute [local instance] HasDerivedCategory.standard

variable {A B : Type} [Category A] [Category B] [Abelian A] [Abelian B]

section

variable (U : Type*) [Category* U] [Abelian U]

abbrev Hplus (n : ℤ) := DerivedCategory.Plus.ι ⋙ DerivedCategory.homologyFunctor U n
abbrev Hcomplex (n : ℤ) := CochainComplex.Plus.ι U ⋙ homologyFunctor U (.up ℤ) n

def toChain (n : ℤ) : DerivedCategory.Plus.Q ⋙ Hplus U n ≅ Hcomplex U n :=
  Functor.isoWhiskerRight (DerivedCategory.Plus.QCompιIso U) _ ≪≫
    Functor.isoWhiskerLeft (CochainComplex.Plus.ι U) (DerivedCategory.homologyFunctorFactors U n)

end

section
variable {U V : Type*} [Category* U] [Category* V] [Abelian U] [Abelian V]
  (F : U ⥤ V) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

def castChain (n : ℤ) : F.mapCochainComplexPlus ⋙ Hcomplex V n ≅ Hcomplex U n ⋙ F :=
  NatIso.ofComponents (fun K => mapped F K.obj n)
    (fun u => ShortComplex.mapHomologyIso_hom_naturality ((shortComplexFunctor _ (.up ℤ) n).map u.hom) F)

end

variable (T : TopCat.{0}) (n : ℤ)

local notation "Q" => Rational.Q T
local notation "J" => Rational.Sh T
local notation "H" => DerivedImage.cohomology T n
local notation "C" => DerivedImage.Sh T
local notation "E" => complexify T

abbrev Efirst := scalarExtension T ⋙ H
abbrev Hfirst := Rational.cohomology T n ⋙ E

def extensionChain : Q ⋙ Efirst T n ≅ Q ⋙ Hfirst T n :=
  Functor.isoWhiskerRight (scalarExtensionIso T) H ≪≫
    Functor.isoWhiskerLeft (E).mapCochainComplexPlus (toChain C n) ≪≫
    castChain E n ≪≫ Functor.isoWhiskerRight (toChain J n).symm E

abbrev beforeQplus := (Functor.whiskeringLeft (Rational.Complex T) (Rational.Derived T) C).obj Q

local instance : (beforeQplus T).Full :=
  Localization.full_whiskeringLeft Q (CochainComplex.Plus.quasiIso J) C
local instance : (beforeQplus T).Faithful :=
  Localization.faithful_whiskeringLeft Q (CochainComplex.Plus.quasiIso J) C

/-- This natural transformation is independent of any scheme, pair or chosen resolution. -/
def cohomologyIso : Efirst T n ≅ Hfirst T n :=
  (beforeQplus T).preimageIso (extensionChain T n)

theorem on_chain (P : Rational.Complex T) :
    (cohomologyIso T n).hom.app ((Q).obj P) = (extensionChain T n).hom.app P :=
  NatTrans.congr_app ((beforeQplus T).map_preimage _) P

end SharpPeriods.RelativeBetti.Coefficients
