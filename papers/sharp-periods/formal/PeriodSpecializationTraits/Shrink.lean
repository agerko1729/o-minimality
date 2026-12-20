module

public import PeriodSpecializationTraits.Chart

@[expose] public section

/-!
# Shrinking the curve while retaining its center
-/

namespace SharpPeriods.SpecializationTraits

open CurveTest

set_option autoImplicit false

noncomputable section

variable {k R : Type} [Field k] [CommRing R] [Algebra k R] {t : R}

namespace Chart

variable (A : Chart k R t) (f : A.A) (hf : IsUnit (A.map f))

/-- Shrinking by an equation invertible at the center leaves the place unchanged. -/
def shrink : Chart k R t where
  A := Localization.Away f
  map := extend A.map f hf
  injective := extend_injective A.map A.injective f hf
  coordinate := algebraMap A.A _ A.coordinate
  parameter := (extend_map A.map f hf _).trans A.parameter
  etale := by
    change (Polynomial.aeval (R := k) ((IsScalarTower.toAlgHom k A.A (Localization.Away f)) A.coordinate)).toRingHom.Etale
    rw [Polynomial.aeval_algHom]
    exact RingHom.Etale.stableUnderComposition _ _ A.etale
      (RingHom.etale_algebraMap.mpr (Algebra.Etale.of_isLocalizationAway f))
  localizes := extend_localizes A.map A.localizes f hf

theorem shrink_contains : A.map.range ≤ (A.shrink f hf).map.range := by
  rintro _ ⟨x,rfl⟩
  exact ⟨algebraMap A.A (Localization.Away f) x,extend_map A.map f hf x⟩

theorem shrink_divide (x : R) {a : A.A} (he : x * A.map f = A.map a) :
    x ∈ (A.shrink f hf).map.range := by
  let B := Localization.Away f
  obtain ⟨u,hu⟩ := IsLocalization.Away.algebraMap_isUnit (S := B) f
  let z := algebraMap A.A B a * (↑u⁻¹ : B)
  have hz : z * algebraMap A.A B f = algebraMap A.A B a := by
    rw [← hu,mul_assoc,Units.inv_mul,mul_one]
  refine ⟨z,hf.mul_right_cancel ?_⟩
  change extend A.map f hf z * A.map f = x * A.map f
  rw [he,← extend_map A.map f hf f,← map_mul,hz,extend_map]

include A in
theorem accommodate (s : Finset R) :
    ∃ C : Chart k R t, ∀ x ∈ s, x ∈ C.map.range := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨A,by simp⟩
  | insert x s _ ih =>
    obtain ⟨C,hC⟩ := ih
    obtain ⟨a,b,hb,he⟩ := C.localizes x
    refine ⟨C.shrink b hb,fun y hy => ?_⟩
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact C.shrink_divide b hb _ he
    · exact C.shrink_contains b hb (hC _ hy)

end Chart

end
end SharpPeriods.SpecializationTraits
