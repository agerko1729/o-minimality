module

public import PeriodCurveTest.Constants
public import PeriodCurveTest.Parameter
public import Mathlib.Analysis.Complex.Cardinality
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.RingTheory.Valuation.LocalSubring

@[expose] public section

/-!
# Complex constants inside an extension of the valuation ring
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.CurveTest

open scoped BigOperators
open SharpPeriods.Lattice

open Cardinal

section Integers

variable {k R H : Type} [Field k] [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field H] [Algebra k H] [Algebra R H] [IsFractionRing R H]
  (T : Trait k R H) (q : ℚ →+* R)

local notation "φ" => algebraMap R H

include q in
theorem Trait.fixed_unit {x : R} (hx : x ≠ 0) (hd : T.diff.op (φ x) = 0) : IsUnit x := by
  obtain ⟨e,u,he⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx T.prime
  by_cases hn : e = 0
  · rw [he,hn,pow_zero,mul_one]; exact u.isUnit
  obtain ⟨v,hv⟩ := T.logarithm u e
  rw [← he,hd] at hv
  have hu : IsUnit (e:R) := by
    rw [← map_natCast q]
    exact (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hn)).map q
  have hh : (e:R) + T.t*v = 0 := IsFractionRing.to_map_eq_zero_iff.mp
    ((mul_eq_zero.mp hv.symm).resolve_right (IsFractionRing.to_map_eq_zero_iff.not.mpr hx))
  exact (T.prime.not_isUnit (isUnit_of_dvd_unit ⟨-v,by rw [mul_neg,eq_neg_iff_add_eq_zero];exact hh⟩ hu)).elim

include T q in
theorem constant_integer (c : k) : ∃ x : R, φ x = algebraMap k H c := by
  by_cases hz : c = 0
  · exact ⟨0,by rw [hz,map_zero,map_zero]⟩
  obtain h|⟨x,hx⟩ := ValuationRing.isInteger_or_isInteger R (algebraMap k H c)
  · exact h
  have hx' : x ≠ 0 := fun h => (inv_ne_zero ((map_ne_zero _).mpr hz)) (hx ▸ (show φ x = 0 by rw [h,map_zero]))
  have hu : IsUnit x := T.fixed_unit q hx' (by rw [hx,← map_inv₀,T.scalar])
  refine ⟨↑hu.unit⁻¹,?_⟩
  apply mul_right_cancel₀ (IsFractionRing.to_map_eq_zero_iff.not.mpr hx')
  have he : (↑hu.unit⁻¹:R)*x = 1 := by
    exact (congrArg ((↑hu.unit⁻¹:R) * ·) hu.unit_spec.symm).trans (Units.inv_mul _)
  rw [← map_mul,he,map_one,hx,mul_inv_cancel₀ ((map_ne_zero _).mpr hz)]

end Integers

section Closure

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
  (V : ValuationSubring Ω) (hk : ∀ c, algebraMap k Ω c ∈ V)

include hk in
theorem algebraic_mem {x : Ω} (hx : IsIntegral k x) : x ∈ V := by
  let : Algebra k V := ((algebraMap k Ω).codRestrict V.toSubring hk).toAlgebra
  let : IsScalarTower k V Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨y,rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp (hx.tower_top (A := V))
  exact y.property

variable [IsAlgClosed Ω] (c : ℂ →+* k) (h : #k ≤ #ℂ) (p : Finset ℂ)

include hk h in
/-- Enlarge the field of constants to its algebraic closure inside
the splitting field. It is isomorphic to the complex numbers
over the specified finite set. -/
theorem complex_constants : ∃ e : ℂ →+* Ω,
    (∀ z ∈ p, e z = algebraMap k Ω (c z)) ∧
    (∀ z, e z ∈ V) ∧ (∀ x : k, ∃ z, e z = algebraMap k Ω x) ∧
    (∀ z, IsIntegral k (e z)) := by
  let C := algebraicClosure k Ω
  let : Algebra ℂ C := ((algebraMap k C).comp c).toAlgebra
  have : IsAlgClosed C := IsAlgClosure.isAlgClosed k
  have hc : #C ≤ #ℂ := (Algebra.IsAlgebraic.cardinalMk_le_max k C).trans (max_le h (aleph0_le_mk ℂ))
  obtain ⟨e,he⟩ := fixed_constants (mk_complex.symm ▸ aleph0_lt_continuum) hc p
  let f := (algebraMap C Ω).comp e.toRingHom
  have hi (z) : IsIntegral k (f z) := (e z).property
  refine ⟨f,fun z hz => ?_,fun z => algebraic_mem V hk (hi z),fun x => ?_,hi⟩
  · exact congrArg (algebraMap C Ω) (he z hz)
  · exact ⟨_,congrArg (algebraMap C Ω) (e.apply_symm_apply (algebraMap k C x))⟩

end Closure

end SharpPeriods.CurveTest
