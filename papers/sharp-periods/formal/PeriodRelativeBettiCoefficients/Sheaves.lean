module

public import PeriodRelativeBettiCoefficients.Evaluation
public import PeriodRelativeBettiCoefficients.Towers

@[expose] public section

/-!
# The map on sheafified cohomology is induced on neighborhoods by extension of scalars
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Coefficients

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace Opposite
open Rational (ModC ModQ exc preExc preExcN sh mapIso sheaf complexify complexN commuteExc commuteExcN)

variable {S X : Type} [TopologicalSpace S] [TopologicalSpace X] (F : Family S X) (k : ℕ)

local notation "C" => Image.sheafify (TopCat.of S)
local notation "B" => complexify (TopCat.of S)
local notation "Q" => Rational.sheaf (TopCat.of S)
local notation "E" => preExc (TopCat.of S)

def changed : (complexN (TopCat.of S)).obj (LocalSystem.sheaves F) ⟶ F.cochainSheaves :=
  (commuteExcN (TopCat.of S) (LocalSystem.presheaves F)).hom ≫ (onNat C).map (coefficients F)

def onSheaves : (B).obj ((LocalSystem.sheaves F).homology k) ⟶ F.cochainSheaves.homology k :=
  (mapIso B (LocalSystem.sheaves F) k).inv ≫ homologyMap (changed F) k

theorem neighborhoods : onSheaves F k ≫ (F.neighborhood k).hom =
    (B).map (LocalSystem.neighborhood F k).hom ≫ (commuteExc (TopCat.of S)).hom.app (LocalSystem.localCohomology k F) ≫
      (C).map (onCohomology F k) :=
  towers Q B E C (commuteExc (TopCat.of S)).hom (LocalSystem.presheaves F) F.cochainPresheaves
    (commuteExcN _ _).hom (coefficients F) k rfl (beforeQ F k) (beforeC F k)

end SharpPeriods.RelativeBetti.Coefficients
