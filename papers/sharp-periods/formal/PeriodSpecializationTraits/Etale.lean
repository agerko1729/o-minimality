module

public import PeriodSpecializationTraits.Center
public import Mathlib.RingTheory.Unramified.LocalRing
public import Mathlib.RingTheory.LocalRing.ResidueField.Separable
public import Mathlib.RingTheory.Smooth.Fiber
public import Mathlib.LinearAlgebra.FreeModule.PID

@[expose] public section

/-!
# The parameter is étale in an open neighborhood of the place
-/

namespace SharpPeriods.SpecializationTraits

open CurveTest

set_option autoImplicit false

noncomputable section

open IsLocalRing

variable {C R : Type} [CommRing C] [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Algebra C R]

theorem center_ne {x : C} (hx : Irreducible (algebraMap C R x)) : center C R ≠ ⊥ := by
  refine (center C R).ne_bot_iff.mpr ⟨x,?_,?_⟩
  · exact (mem_maximalIdeal _).mpr hx.not_isUnit
  · exact fun h => hx.ne_zero (h ▸ map_zero _)

variable (A : Type) [CommRing A] [IsDedekindDomain C] [Algebra A C] [Algebra A R]
  [IsScalarTower A C R] [Module.Finite A C] [IsLocalization.AtPrime R (center C R)]
  {t : A} (ht : Irreducible (algebraMap A R t))

include ht in
theorem unramified (k : Type) [Field k] [CharZero k] [Algebra k A] :
    Algebra.IsUnramifiedAt A (center C R) := by
  let q := center C R
  let p := q.under A
  let B := Localization.AtPrime q
  have hu : Irreducible (algebraMap C R (algebraMap A C t)) := by
    rw [← IsScalarTower.algebraMap_apply]; exact ht
  have : IsDiscreteValuationRing B :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain C (center_ne hu) B
  let e := IsLocalization.algEquiv q.primeCompl R B
  have hz : Irreducible (algebraMap A B t) := by
    rw [IsScalarTower.algebraMap_apply A C B,← e.commutes]
    exact hu.map e
  have hh : ∀ x : A, algebraMap A B x ∈ maximalIdeal B ↔ x ∈ p := by
    intro x
    rw [IsScalarTower.algebraMap_apply A C B,IsLocalization.AtPrime.to_map_mem_maximal_iff B q]
    rfl
  let := Localization.AtPrime.algebraOfLiesOver p q
  have : CharZero p.ResidueField := charZero_of_injective_ringHom
    ((algebraMap A p.ResidueField).comp (algebraMap k A)).injective
  refine (Algebra.isUnramifiedAt_iff_map_eq A p q).mpr ⟨inferInstance,?_⟩
  apply le_antisymm
  · exact Ideal.map_le_iff_le_comap.mpr fun x hx => (hh x).mpr hx
  · rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp hz,Ideal.span_singleton_le_iff_mem]
    exact Ideal.mem_map_of_mem _ ((hh t).mp ((mem_maximalIdeal _).mpr hz.not_isUnit))

include ht in
theorem etale [IsDomain A] [IsPrincipalIdealRing A] (hj : Function.Injective (algebraMap A C))
    (k : Type) [Field k] [CharZero k] [Algebra k A] :
    ∃ f : C, IsUnit (algebraMap C R f) ∧ Algebra.Etale A (Localization.Away f) := by
  have : Module.IsTorsionFree A C := Module.isTorsionFree_iff_algebraMap_injective.mpr hj
  have : Algebra.IsUnramifiedAt A (center C R) := unramified A ht k
  have : Module.Free A C := inferInstance
  have : Algebra.FinitePresentation A C := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : Algebra.IsEtaleAt A (center C R) :=
    Algebra.IsEtaleAt.of_isUnramifiedAt_of_flat (center C R)
  obtain ⟨f,hf,he⟩ := Algebra.exists_etale_of_isEtaleAt (R := A) (center C R)
  exact ⟨f,(outside C R _).mp hf,he⟩

end
end SharpPeriods.SpecializationTraits
