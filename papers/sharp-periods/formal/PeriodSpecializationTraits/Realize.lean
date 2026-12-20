module

public import PeriodSpecializationTraits.Shrink

@[expose] public section

/-!
# Spreading any generic curve map over a smooth punctured curve
-/

namespace SharpPeriods.SpecializationTraits

open CurveTest

set_option autoImplicit false

noncomputable section

/-!
## Regular functions on the punctured curve chart
-/

section Puncture

variable {k R L : Type} [Field k] [CommRing R] [Field L] [Algebra k R] [Algebra k L]
  [Algebra R L] [IsScalarTower k R L] [IsFractionRing R L]
  (T : Trait k R L) (A : Chart k R T.t)

/-- No embedding of the rest of the affine base into the local ring is needed. -/
abbrev puncture := Localization.Away A.coordinate

def pull : A.A →ₐ[k] L := (IsScalarTower.toAlgHom k R L).comp A.map

omit [IsFractionRing R L] in
theorem pull_coordinate : pull T A A.coordinate = algebraMap R L T.t :=
  congrArg (algebraMap R L) A.parameter

theorem pull_unit : IsUnit (pull T A A.coordinate) := by
  rw [pull_coordinate]
  exact isUnit_iff_ne_zero.mpr (IsFractionRing.to_map_eq_zero_iff.not.mpr T.prime.ne_zero)

def openMap : puncture T A →ₐ[k] L := extend (pull T A) A.coordinate (pull_unit T A)

theorem openMap_map (z : A.A) :
    openMap T A (algebraMap A.A (puncture T A) z) = algebraMap R L (A.map z) :=
  extend_map _ _ _ _

theorem openMap_injective : Function.Injective (openMap T A) :=
  extend_injective _ ((IsFractionRing.injective R L).comp A.injective) _ _

theorem openMap_contains {x : L} {z : R} (hz : z ∈ A.map.range)
    {n : ℕ} (hx : x * algebraMap R L T.t ^ n = algebraMap R L z) :
    x ∈ (openMap T A).range := by
  obtain ⟨a,rfl⟩ := hz
  obtain ⟨u,hu⟩ := IsLocalization.Away.algebraMap_isUnit (S := puncture T A) A.coordinate
  let y := algebraMap A.A (puncture T A) a * (↑u⁻¹ : puncture T A)^n
  have he : y * algebraMap A.A (puncture T A) A.coordinate ^ n =
      algebraMap A.A (puncture T A) a := by
    rw [← hu,mul_assoc,← mul_pow,Units.inv_mul,one_pow,mul_one]
  have hn : algebraMap R L T.t ≠ 0 := IsFractionRing.to_map_eq_zero_iff.not.mpr T.prime.ne_zero
  refine ⟨y,mul_right_cancel₀ (pow_ne_zero n hn) ?_⟩
  have he' := congrArg (openMap T A) he
  rw [map_mul,map_pow,openMap_map,A.parameter,openMap_map] at he'
  exact he'.trans hx.symm

variable [IsDomain R] [IsDiscreteValuationRing R]

omit [Algebra k R] [IsScalarTower k R L] in
theorem poles (x : L) : ∃ (z : R) (n : ℕ), x * algebraMap R L T.t ^ n = algebraMap R L z := by
  obtain ⟨⟨a,b⟩,he⟩ := IsLocalization.surj (nonZeroDivisors R) x
  obtain ⟨n,u,hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (nonZeroDivisors.ne_zero b.prop) T.prime
  refine ⟨a * ↑u⁻¹,n,?_⟩
  rw [map_mul,← he,hu,mul_assoc,← map_mul,mul_right_comm,Units.mul_inv,one_mul,map_pow]

end Puncture

/-!
## Spreading any generic curve map over a smooth punctured curve
-/

section Realize

variable {k R L K : Type} [Field k] [IsAlgClosed k] [CharZero k]
  [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field L]
  [Algebra k R] [Algebra k L] [Algebra R L] [IsScalarTower k R L] [IsFractionRing R L]
  [CommRing K] [Algebra k K] [Algebra.FiniteType k K]
  (T : Trait k R L) (g : K →ₐ[k] L)

/-- The generic map can have poles or lie entirely in a closed subvariety. -/
theorem realize : ∃ (A : Chart k R T.t) (f : K →ₐ[k] puncture T A),
    (openMap T A).comp f = g := by
  classical
  obtain ⟨s,hs⟩ := Algebra.FiniteType.out (R := k) (A := K)
  choose z n hz using fun x : K => poles T (g x)
  obtain ⟨A,hA⟩ := (chart T).some.accommodate (s.image z)
  let B := openMap T A
  have hc : (⊤ : Subalgebra k K) ≤ B.range.comap g := by
    rw [← hs]
    apply Algebra.adjoin_le
    intro x hx
    exact openMap_contains T A (hA _ (Finset.mem_image_of_mem z hx)) (hz x)
  let j := g.codRestrict B.range fun x => hc (show x ∈ (⊤ : Subalgebra k K) by trivial)
  let e := AlgEquiv.ofInjective B (openMap_injective T A)
  refine ⟨A,e.symm.toAlgHom.comp j,?_⟩
  ext x
  exact congrArg Subtype.val (e.apply_symm_apply (j x))

end Realize

end
end SharpPeriods.SpecializationTraits
