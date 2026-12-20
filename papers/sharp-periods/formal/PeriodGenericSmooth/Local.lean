module

public import PeriodGenericSmooth.Cotangent
public import Mathlib.RingTheory.LocalRing.Module

@[expose] public section

/-!
# A residue field test for changing the ground ring of a smooth local algebra
-/

noncomputable section

open Set Function TensorProduct
open scoped Classical TensorProduct KaehlerDifferential

namespace SharpPeriods.GenericSmooth

open KaehlerDifferential Algebra

variable (K R S : Type) [CommRing K] [CommRing R] [CommRing S]
  [Algebra K R] [Algebra R S] [Algebra K S] [IsScalarTower K R S]

variable (L : Type) [CommRing L] [Algebra K L] [Algebra R L] [Algebra S L]
  [IsScalarTower K R L] [IsScalarTower K S L] [IsScalarTower R S L]

theorem compose (w : Ω[R⁄K]) :
    KaehlerDifferential.map K K S L (KaehlerDifferential.map K K R S w) =
      KaehlerDifferential.map K K R L w := by
  have h : (KaehlerDifferential.map K K S L).restrictScalars R ∘ₗ
      KaehlerDifferential.map K K R S = KaehlerDifferential.map K K R L := by
    ext z
    simp [IsScalarTower.algebraMap_apply R S L]
  exact DFunLike.congr_fun h w

theorem tensor (v : L ⊗[S] (S ⊗[R] Ω[R⁄K])) :
    mapBaseChange K S L ((mapBaseChange K R S).lTensor L v) =
      mapBaseChange K R L (AlgebraTensorModule.cancelBaseChange R S L L Ω[R⁄K] v) := by
  induction v using TensorProduct.inductionOn with
  | add x y hx hy => simp [hx,hy]
  | tmul x u =>
    induction u using TensorProduct.inductionOn with
    | add a b ha hb => simp only [tmul_add,map_add,ha,hb]
    | tmul y w =>
      rw [LinearMap.lTensor_tmul,mapBaseChange_tmul,mapBaseChange_tmul,
        AlgebraTensorModule.cancelBaseChange_tmul,mapBaseChange_tmul,map_smul,compose]
      exact (smul_comm x y _).trans (smul_assoc ..).symm

theorem base_injective [FormallySmooth R L] :
    Injective ((mapBaseChange K R S).lTensor L) := by
  intro x y h
  apply (AlgebraTensorModule.cancelBaseChange R S L L Ω[R⁄K]).injective
  apply inject K R L
  rw [← tensor,← tensor,h]

theorem at_residue [IsLocalRing S] [FormallySmooth K S]
    [Module.Finite R Ω[R⁄K]] [Module.Finite S Ω[S⁄K]]
    [FormallySmooth R (IsLocalRing.ResidueField S)] :
    FormallySmooth R S := by
  have : Module.Free S Ω[S⁄K] := Module.free_of_flat_of_isLocalRing
  exact of_split K R S ((IsLocalRing.split_injective_iff_lTensor_residueField_injective _).mpr
    (base_injective K R S (IsLocalRing.ResidueField S)))

end SharpPeriods.GenericSmooth
