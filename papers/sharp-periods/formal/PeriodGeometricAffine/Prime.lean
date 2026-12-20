module

public import PeriodTensorConnection.Projective

@[expose] public section

/-!
# Flatness of the quotient by a minimal prime of a reduced algebra
-/

noncomputable section

open Set Filter Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry

namespace SharpPeriods.GeometricAffine

variable {A : Type} [CommRing A] [Algebra ℂ A] (P : Ideal A)

omit [Algebra ℂ A] in
theorem killed [_root_.IsReduced A] (h : P ∈ minimalPrimes A) {a : A} (ha : a ∈ P) :
    ∃ t ∉ P, t*a = 0 := by
  have := h.1.1
  let L := Localization.AtPrime P
  have : Subsingleton (PrimeSpectrum L) := IsLocalization.subsingleton_primeSpectrum_of_mem_minimalPrimes P h L
  have : _root_.IsReduced L := inferInstance
  have hm : algebraMap A L a ∈ IsLocalRing.maximalIdeal L := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P L]
    exact Ideal.mem_map_of_mem _ ha
  have he : algebraMap A L a ∈ PrimeSpectrum.vanishingIdeal (univ : Set (PrimeSpectrum L)) := by
    rw [PrimeSpectrum.mem_vanishingIdeal]
    intro p _
    rwa [Subsingleton.elim p (⟨IsLocalRing.maximalIdeal L,inferInstance⟩ : PrimeSpectrum L)]
  rw [PrimeSpectrum.vanishingIdeal_univ,nilradical_eq_zero] at he
  obtain ⟨t,ht⟩ := (IsLocalization.map_eq_zero_iff P.primeCompl L a).1 he
  exact ⟨t,t.property,ht⟩

theorem stable [_root_.IsReduced A] (h : P ∈ minimalPrimes A)
    (δ : Derivation ℂ A A) {a : A} (ha : a ∈ P) : δ a ∈ P := by
  obtain ⟨t,ht,hz⟩ := killed P h ha
  have he : t * δ a + a * δ t ∈ P := by
    change t • δ a + a • δ t ∈ P
    rw [← δ.leibniz,hz,map_zero]
    exact P.zero_mem
  exact (h.1.1.mem_or_mem ((P.add_mem_iff_left (P.mul_mem_right _ ha)).mp he)).resolve_left ht

end SharpPeriods.GeometricAffine
