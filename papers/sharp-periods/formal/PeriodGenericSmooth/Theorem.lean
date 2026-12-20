module

public import PeriodGenericSmooth.Generic

@[expose] public section

/-!
# Generic smoothness of absolutely smooth complex algebras
-/

noncomputable section

open Set Function TensorProduct
open scoped Classical TensorProduct KaehlerDifferential

namespace SharpPeriods.GenericSmooth

open Algebra IsLocalRing

variable (A B : Type) [CommRing A] [IsDomain A] [Algebra ℂ A] [FiniteType ℂ A]
  [CommRing B] [Algebra ℂ B] [Algebra A B] [IsScalarTower ℂ A B] [Smooth ℂ B]

/-- A single denominator works at all points, including those of components
that disappear after shrinking. It remains valid on smaller principal opens. -/
theorem shrink : ∃ a : A, a ≠ 0 ∧
    ∀ b : A, a ∣ b → Smooth A (Localization.Away (algebraMap A B b)) := by
  have : IsNoetherianRing A := FiniteType.isNoetherianRing ℂ A
  have : FinitePresentation A B := FinitePresentation.of_finiteType.mp
    (FiniteType.of_restrictScalars_finiteType ℂ A B)
  obtain ⟨I,hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).mp
    (isOpen_smoothLocus (R := A) (A := B)).isClosed_compl
  let T := (nonZeroDivisors A).map (algebraMap A B)
  have e : ¬ Disjoint (I : Set B) (T : Set B) := by
    intro h
    obtain ⟨P,hP,he,hd⟩ := I.exists_le_prime_disjoint T h
    have : P.IsPrime := hP
    let z : PrimeSpectrum B := ⟨P,hP⟩
    have bad : z ∈ (smoothLocus A B)ᶜ := hI.symm ▸ (PrimeSpectrum.mem_zeroLocus z _).mpr he
    apply bad
    apply generic A B P
    intro a ha
    by_contra hn
    exact Set.disjoint_left.mp hd ha ⟨a,mem_nonZeroDivisors_iff_ne_zero.mpr hn,rfl⟩
  obtain ⟨_,ha,a,h,rfl⟩ := Set.not_disjoint_iff.mp e
  refine ⟨a,mem_nonZeroDivisors_iff_ne_zero.mp h,fun b hb =>
    basicOpen_subset_smoothLocus_iff_smooth.mp fun z hz => ?_⟩
  by_contra hn
  have hg : z ∈ PrimeSpectrum.zeroLocus (I : Set B) := hI ▸ hn
  have hm := (PrimeSpectrum.mem_zeroLocus z _).mp hg ha
  obtain ⟨u,rfl⟩ := hb
  exact hz (by rw [map_mul]; exact z.asIdeal.mul_mem_right _ hm)

def Claims : Prop :=
  ∀ (A B : Type) [CommRing A] [IsDomain A] [Algebra ℂ A] [FiniteType ℂ A]
    [CommRing B] [Algebra ℂ B] [Algebra A B] [IsScalarTower ℂ A B] [Smooth ℂ B],
    ∃ a : A, a ≠ 0 ∧ ∀ b : A, a ∣ b → Smooth A (Localization.Away (algebraMap A B b))

theorem verified : Claims := shrink

end SharpPeriods.GenericSmooth
