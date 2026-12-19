module

public import PeriodNearby.Trait

@[expose] public section

/-!
# Reflection of integrality along a ramified map of discrete valuation rings
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Nearby

open scoped BigOperators

open SharpPeriods.Lattice IsLocalRing IsDiscreteValuationRing

variable {R K S L : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [IsDiscreteValuationRing R]
  [CommRing S] [Field L] [Algebra S L] [IsFractionRing S L]
  [Algebra R S] [Algebra R L] [IsScalarTower R S L]
  (g : K →ₐ[R] L) {t : R} (ht : Irreducible t) (hv : ¬ IsUnit (algebraMap R S t))

include ht hv in
theorem reflects_unit (a : R) (h : IsUnit (algebraMap R S a)) : IsUnit a := by
  by_contra ha
  have ha' : a ∈ maximalIdeal R := by simpa only [mem_maximalIdeal,mem_nonunits_iff] using ha
  rw [(irreducible_iff_uniformizer _).mp ht,Ideal.mem_span_singleton] at ha'
  exact hv (isUnit_of_dvd_unit (map_dvd (algebraMap R S) ha') h)

include ht hv in
theorem integral_iff (x : K) : InRing S (g x) ↔ InRing R x := by
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨⟨a,b⟩,he⟩ := IsLocalization.surj (nonZeroDivisors R) x
    have hb : algebraMap R K (b:R) ≠ 0 :=
      IsFractionRing.to_map_eq_zero_iff.not.mpr (nonZeroDivisors.ne_zero b.prop)
    rcases ValuationRing.dvd_total (b:R) a with ⟨w,hw⟩ | ⟨w,hw⟩
    · refine ⟨w,mul_right_cancel₀ hb ?_⟩
      rw [he,hw,map_mul,mul_comm]
    have hu : x * algebraMap R K w = 1 := by
      apply mul_right_cancel₀ hb
      rw [mul_right_comm,he,← map_mul,← hw,one_mul]
    have hu' : IsUnit (algebraMap R S w) := by
      apply isUnit_iff_dvd_one.mpr
      refine ⟨z,IsFractionRing.injective S L ?_⟩
      rw [map_one,map_mul,hz,← IsScalarTower.algebraMap_apply,← g.commutes,← map_mul,mul_comm,hu,map_one]
    have hu'' := reflects_unit ht hv _ hu'
    apply InRing.of_unit_mul hu''
    rw [hu]
    exact ⟨1,map_one _⟩
  · rintro ⟨v,rfl⟩
    exact ⟨algebraMap R S v,(IsScalarTower.algebraMap_apply R S L v).symm.trans (g.commutes v).symm⟩

end SharpPeriods.Nearby
