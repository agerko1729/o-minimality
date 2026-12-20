module

public import PeriodCurveTest.Model
public import PeriodCurveTest.Derivatives
public import Mathlib.RingTheory.Kaehler.Basic

@[expose] public section

/-!
# Euler derivations preserve the local ring of a normal curve
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.CurveTest

open scoped BigOperators
open SharpPeriods.Lattice

open IsDiscreteValuationRing

variable {k R L : Type} [Field k] [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field L] [Algebra k R] [Algebra k L] [Algebra R L]
  [IsScalarTower k R L] [IsFractionRing R L] {t : R} (ht : Irreducible t)

local notation "φ" => algebraMap R L

include ht in
theorem scalar_full : Nearby.Full t (LinearMap.range (Algebra.linearMap R L)) := by
  intro x
  obtain ⟨⟨a,b⟩,h⟩ := IsLocalization.surj (nonZeroDivisors R) x
  obtain ⟨n,u,he⟩ := eq_unit_mul_pow_irreducible (nonZeroDivisors.ne_zero b.2) ht
  refine ⟨n,↑u⁻¹*a,?_⟩
  change φ ((↑u⁻¹:R)*a) = t^n • x
  rw [map_mul,← h,he,map_mul,mul_left_comm,← mul_assoc (φ (↑u⁻¹:R)),← map_mul,Units.inv_mul,
    map_one,one_mul,Algebra.smul_def,mul_comm]

include ht in
theorem separate {x : L} (h : ∀ n : ℕ, ∃ y : R, x = φ (t^n*y)) : x = 0 := by
  obtain ⟨z,hz⟩ := h 0
  rw [pow_zero,one_mul] at hz
  by_contra hx
  obtain ⟨n,u,hu⟩ := eq_unit_mul_pow_irreducible (fun he : z = 0 => hx (by rw [hz,he,map_zero])) ht
  obtain ⟨w,hw⟩ := h (n+1)
  have he : (u:R)*t^n = t^(n+1)*w := hu.symm.trans (IsFractionRing.injective R L (hz.symm.trans hw))
  rw [mul_comm,pow_succ,mul_assoc] at he
  exact ht.not_isUnit (isUnit_of_dvd_unit ⟨w,mul_left_cancel₀ (pow_ne_zero _ ht.ne_zero) he⟩ u.isUnit)

variable (D : RingDerivative L) (hc : ∀ c, D.op (algebraMap k L c) = 0)

def relative : Derivation k R L := Derivation.mk'
  { toFun x := D.op (φ x)
    map_add' x y := by rw [map_add,map_add]
    map_smul' c x := by
      change D.op (φ (c • x)) = c • D.op (φ x)
      rw [Algebra.smul_def,map_mul,D.product,← IsScalarTower.algebraMap_apply k R L,hc,
        zero_mul,zero_add,Algebra.smul_def] }
  (by
    intro a b
    change D.op (φ (a*b)) = a • D.op (φ b) + b • D.op (φ a)
    rw [map_mul,D.product,Algebra.smul_def,Algebra.smul_def,mul_comm (D.op _),add_comm])

include ht hc in
theorem pole_bound [Algebra.EssFiniteType k R] :
    ∃ n : ℕ, ∀ x : R, ∃ y : R, φ (t^n) * D.op (φ x) = φ y := by
  let d := relative (R := R) D hc
  let P := d.liftKaehlerDifferential.range
  have hp : P.FG := by
    rw [show P = Submodule.map d.liftKaehlerDifferential ⊤ from LinearMap.range_eq_map _]
    exact Module.Finite.fg_top.map _
  obtain ⟨n,hn⟩ := Nearby.uniform hp (fun x _ => scalar_full (L := L) ht x)
  refine ⟨n,fun x => ?_⟩
  have h : D.op (φ x) ∈ P := ⟨KaehlerDifferential.D k R x,d.liftKaehlerDifferential_comp_D x⟩
  obtain ⟨y,hy⟩ := hn (lower_mem _ _ h)
  exact ⟨y,by rw [← Algebra.smul_def]; exact hy.symm⟩

variable [IsAlgClosed k] (C : Model k R)

include ht hc C

/-- If the derivative of the parameter vanishes modulo the
parameter, the same holds throughout the local ring. -/
theorem preserve {a : R} (ha : D.op (φ t) = φ (t*a)) :
    ∀ x : R, ∃ y : R, D.op (φ x) = φ (t*y) := by
  let : Algebra.EssFiniteType k R := C.essential
  let H := fun n : ℕ => ∀ x : R, ∃ y : R, φ (t^n) * D.op (φ x) = φ y
  have improve (n : ℕ) (h : H n) (x : R) : ∃ y : R, φ (t^n) * D.op (φ x) = φ (t*y) := by
    obtain ⟨c,z,rfl⟩ := C.digit ht x
    obtain ⟨b,hb⟩ := h z
    refine ⟨t^n*a*z+b,?_⟩
    rw [map_add,map_add,← IsScalarTower.algebraMap_apply k R L,hc,zero_add,map_mul,D.product,ha]
    simp only [map_mul,map_add]
    rw [← hb]
    ring
  have reduce (n) : H n → H 0 := by
    induction n with
    | zero => exact id
    | succ n ih =>
      intro h
      refine ih (fun x => ?_)
      obtain ⟨y,hy⟩ := improve (n+1) h x
      rw [pow_succ',map_mul,mul_assoc,map_mul] at hy
      exact ⟨y,mul_left_cancel₀ (IsFractionRing.to_map_eq_zero_iff.not.mpr ht.ne_zero) hy⟩
  obtain ⟨n,h⟩ := pole_bound ht D hc
  simpa only [pow_zero,map_one,one_mul] using improve 0 (reduce n h)

/-- A derivative killing the ground field and a uniformizer
vanishes. This also gives independence of the chosen curve model. -/
theorem killed (he : D.op (φ t) = 0) (x : L) : D.op x = 0 := by
  have h (n : ℕ) : ∀ y : R, ∃ z : R, D.op (φ y) = φ (t^n*z) := by
    induction n with
    | zero =>
      intro y
      obtain ⟨z,hz⟩ := preserve ht D hc C (a := 0) (by simp [he]) y
      exact ⟨t*z,by rwa [pow_zero,one_mul]⟩
    | succ n ih =>
      intro y
      obtain ⟨c,z,rfl⟩ := C.digit ht y
      obtain ⟨b,hb⟩ := ih z
      refine ⟨b,?_⟩
      rw [map_add,map_add,← IsScalarTower.algebraMap_apply k R L,hc,zero_add,map_mul,D.product,he,
        zero_mul,zero_add,hb,← map_mul,← mul_assoc,← pow_succ']
  have hz (y : R) : D.op (φ y) = 0 := separate ht (fun n => h n y)
  obtain ⟨⟨a,b⟩,ha⟩ := IsLocalization.surj (nonZeroDivisors R) x
  have hb := D.product x (φ b)
  rw [ha,hz,hz,mul_zero,add_zero] at hb
  exact (mul_eq_zero.mp hb.symm).resolve_right (IsFractionRing.to_map_eq_zero_iff.not.mpr (nonZeroDivisors.ne_zero b.2))

end SharpPeriods.CurveTest
