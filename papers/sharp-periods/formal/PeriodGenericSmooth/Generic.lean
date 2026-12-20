module

public import PeriodGenericSmooth.Local
public import Mathlib.RingTheory.Smooth.Field
public import Mathlib.RingTheory.Smooth.Locus
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-!
# Smoothness at each prime above the generic point
-/

noncomputable section

open Set Function TensorProduct
open scoped Classical TensorProduct KaehlerDifferential

namespace SharpPeriods.GenericSmooth


open Algebra IsLocalRing

theorem field (R L : Type) [CommRing R] [IsDomain R] [CharZero R] [Field L] [Algebra R L]
    [EssFiniteType R L] (hi : Injective (algebraMap R L)) : FormallySmooth R L := by
  let K := FractionRing R
  let _ : Algebra K L := (IsFractionRing.lift (K := K) hi).toAlgebra
  have : IsScalarTower R K L := IsScalarTower.of_algebraMap_eq fun x =>
    (IsFractionRing.lift_algebraMap (K := K) hi x).symm
  have : EssFiniteType K L := EssFiniteType.of_comp R K L
  have : FormallySmooth R K := .of_isLocalization (nonZeroDivisors R)
  exact FormallySmooth.comp R K L

variable (A B : Type) [CommRing A] [IsDomain A] [Algebra ℂ A] [FiniteType ℂ A]
  [CommRing B] [Algebra ℂ B] [Algebra A B] [IsScalarTower ℂ A B] [Smooth ℂ B]

theorem generic (P : Ideal B) [P.IsPrime] (h : ∀ a : A, algebraMap A B a ∈ P → a = 0) :
    IsSmoothAt A P := by
  let T := Localization.AtPrime P
  let L := ResidueField T
  have : CharZero A := charZero_of_injective_algebraMap (algebraMap ℂ A).injective
  have : EssFiniteType ℂ T := EssFiniteType.comp ℂ B T
  have : EssFiniteType A T := EssFiniteType.of_comp ℂ A T
  have : EssFiniteType A L := EssFiniteType.comp A T L
  have : FormallySmooth B T := .of_isLocalization P.primeCompl
  have : FormallySmooth ℂ T := .comp ℂ B T
  have hi : Injective (algebraMap A L) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro a ha
    apply h a
    rw [IsScalarTower.algebraMap_apply A T L,IsScalarTower.algebraMap_apply A B T] at ha
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff T P _).mp
      ((residue_eq_zero_iff _).mp ha)
  have := field A L hi
  exact at_residue ℂ A T

end SharpPeriods.GenericSmooth
