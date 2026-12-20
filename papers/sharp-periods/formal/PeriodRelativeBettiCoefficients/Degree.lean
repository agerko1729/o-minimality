module

public import PeriodRelativeBettiCoefficients.Functors

@[expose] public section

/-!
# Scalar extension commutes with the passage from natural to integer degrees
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Coefficients

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits HomologicalComplex ComplexShape
open Rational (sh mapIso pushPositive)

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

abbrev onInt := F.mapHomologicalComplex (.up ℤ)

def mapped (K : CochainComplex A ℤ) (n : ℤ) :
    ((onInt F).obj K).homology n ≅ F.obj (K.homology n) := (K.sc n).mapHomologyIso F

variable (K : CochainComplex A ℕ) (n : ℕ)

abbrev natInt := embeddingUpNat
theorem index : natInt.f n = (n:ℤ) := rfl

def expanded : (onInt F).obj (K.extend natInt) ≅ ((onNat F).obj K).extend natInt :=
  pushPositive F K

omit [PreservesFiniteLimits F] [PreservesFiniteColimits F] in
theorem expands : (expanded F K).hom.f (n:ℤ) ≫ (((onNat F).obj K).extendXIso natInt (index n)).hom =
    F.map (K.extendXIso natInt (index n)).hom := by
  change (F.map (K.extendXIso natInt (index n)).hom ≫
    (((onNat F).obj K).extendXIso natInt (index n)).inv) ≫ _ = _
  rw [Category.assoc,Iso.inv_hom_id,Category.comp_id]

def intCycles (K : CochainComplex A ℤ) (n : ℤ) :
    ((onInt F).obj K).cycles n ≅ F.obj (K.cycles n) := (K.sc n).mapCyclesIso F

def natCycles :
    ((onNat F).obj K).cycles n ≅ F.obj (K.cycles n) := (K.sc n).mapCyclesIso F

theorem adjusted :
    homologyMap (expanded F K).hom (n:ℤ) ≫
      (((onNat F).obj K).extendHomologyIso natInt (index n)).hom ≫ (mapIso F K n).hom =
    (mapped F (K.extend natInt) n).hom ≫ F.map (K.extendHomologyIso natInt (index n)).hom := by
  let P := K.extend natInt
  let L := (onNat F).obj K
  let M := (onInt F).obj P
  let b := (expanded F K).hom
  have ht : (intCycles F P n).hom ≫ F.map (P.iCycles n) = M.iCycles n :=
    ShortComplex.mapCyclesIso_hom_iCycles _ _
  have hw : (natCycles F K n).hom ≫ F.map (K.iCycles n) = L.iCycles n :=
    ShortComplex.mapCyclesIso_hom_iCycles _ _
  have hc : cyclesMap b (n:ℤ) ≫ (L.extendCyclesIso natInt (index n)).hom ≫ (natCycles F K n).hom =
      (intCycles F P n).hom ≫ F.map (K.extendCyclesIso natInt (index n)).hom := by
    apply (cancel_mono (F.map (K.iCycles n))).mp
    simp only [Category.assoc]
    rw [hw,extendCyclesIso_hom_iCycles,cyclesMap_i_assoc,expands,← F.map_comp,
      extendCyclesIso_hom_iCycles,F.map_comp,reassoc_of% ht]
  have hπ : M.homologyπ n ≫ (mapped F P n).hom = (intCycles F P n).hom ≫ F.map (P.homologyπ n) :=
    projection (P.sc n) F
  have hp : L.homologyπ n ≫ (mapIso F K n).hom = (natCycles F K n).hom ≫ F.map (K.homologyπ n) :=
    projection (K.sc n) F
  apply (cancel_epi (M.homologyπ n)).mp
  rw [homologyπ_naturality_assoc,homologyπ_extendHomologyIso_hom_assoc,hp,reassoc_of% hc,
    reassoc_of% hπ,← F.map_comp,← F.map_comp,homologyπ_extendHomologyIso_hom]

end SharpPeriods.RelativeBetti.Coefficients
