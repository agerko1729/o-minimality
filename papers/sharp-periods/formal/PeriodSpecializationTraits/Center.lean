module

public import PeriodSpecializationTraits.Normalization
public import Mathlib.RingTheory.DedekindDomain.Dvr

@[expose] public section

/-!
# The place is the local ring of its center on the normalization
-/

namespace SharpPeriods.SpecializationTraits

open CurveTest

set_option autoImplicit false

noncomputable section

open IsLocalRing

variable (C R : Type) [CommRing C] [CommRing R] [IsLocalRing R] [Algebra C R]

def center : Ideal C := (maximalIdeal R).comap (algebraMap C R)

instance : (center C R).IsPrime := by unfold center; infer_instance

theorem outside (x : C) : x ∉ center C R ↔ IsUnit (algebraMap C R x) :=
  notMem_maximalIdeal

variable [IsDedekindDomain C]

theorem local_dvd {p : Ideal C} [p.IsPrime] (a b : C)
    (h : algebraMap C (Localization.AtPrime p) a ∣ algebraMap C (Localization.AtPrime p) b) :
    ∃ x y : C, y ∉ p ∧ a*x = b*y := by
  let S := Localization.AtPrime p
  obtain ⟨w,hw⟩ := h
  obtain ⟨⟨x,y⟩,hy⟩ := IsLocalization.surj p.primeCompl w
  refine ⟨x,y,y.prop,IsLocalization.injective S p.primeCompl_le_nonZeroDivisors ?_⟩
  rw [map_mul,map_mul,hw,mul_assoc,hy]

variable [IsDomain R] (L : Type) [Field L] [Algebra C L] [Algebra R L] [IsScalarTower C R L]
  [IsFractionRing C L] [IsFractionRing R L]

include L in
theorem local_ring (hp : center C R ≠ ⊥) : IsLocalization.AtPrime R (center C R) := by
  let p := center C R
  let S := Localization.AtPrime p
  have : IsDiscreteValuationRing S :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain C hp S
  have hj : Function.Injective (algebraMap C R) := by
    intro x y he
    apply IsFractionRing.injective C L
    simp only [IsScalarTower.algebraMap_apply C R L,he]
  refine (isLocalization_iff p.primeCompl R).mpr
    ⟨fun a => (outside C R a).mp a.prop,?_,fun h => ⟨1,by rw [hj h]⟩⟩
  intro z
  obtain ⟨⟨a,b⟩,hab⟩ := IsLocalization.surj (nonZeroDivisors C) (algebraMap R L z)
  let g := algebraMap C R
  have he : z * g b = g a := by
    apply IsFractionRing.injective R L
    rw [map_mul,← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply]
    exact hab
  have hb : g b ≠ 0 := (map_ne_zero_iff g hj).mpr (nonZeroDivisors.ne_zero b.prop)
  rcases ValuationRing.dvd_total (algebraMap C S b) (algebraMap C S a) with h | h
  · obtain ⟨x,y,hy,hx⟩ := local_dvd C _ _ h
    refine ⟨⟨x,⟨y,hy⟩⟩,mul_right_cancel₀ hb ?_⟩
    change z * g y * g b = g x * g b
    rw [mul_right_comm,he,← map_mul,← hx,map_mul,mul_comm]
  · obtain ⟨x,y,hy,hx⟩ := local_dvd C _ _ h
    have hw : z * g x = g y := by
      apply mul_right_cancel₀ hb
      rw [mul_right_comm,he,← map_mul,hx,map_mul,mul_comm]
    have ht := (outside C R y).mp hy
    rw [← hw] at ht
    exact ⟨⟨y,⟨x,(outside C R x).mpr (isUnit_of_mul_isUnit_right ht)⟩⟩,hw⟩

end
end SharpPeriods.SpecializationTraits
