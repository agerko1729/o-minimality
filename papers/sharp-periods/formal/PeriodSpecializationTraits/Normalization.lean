module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Adjoin.Polynomial.Transcendental
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import PeriodCurveTest.Trait

@[expose] public section

/-!
# Algebraic places over the affine line
-/

namespace SharpPeriods.SpecializationTraits

open CurveTest

set_option autoImplicit false

noncomputable section

/-!
## The normalization of the affine line inside a local ring
-/

section Integral

variable {P R L : Type} [CommRing P] [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
  [Field L] [Algebra P R] [Algebra P L] [Algebra R L] [IsScalarTower P R L]
  [IsFractionRing R L]

/-- Integrality over the parameter ring forces integrality at the place. -/
theorem normalization : IsIntegralClosure (integralClosure P R) P L where
  algebraMap_injective := (IsFractionRing.injective R L).comp Subtype.val_injective
  isIntegral_iff := by
    intro x
    constructor
    · intro hx
      obtain ⟨y,rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (hx.tower_top (A := R))
      have hy : IsIntegral P y := isIntegral_algebraMap_iff.mp hx
      exact ⟨⟨y,hy⟩,rfl⟩
    · rintro ⟨y,rfl⟩
      change IsIntegral P (algebraMap R L y.val)
      exact IsIntegral.algebraMap y.prop

variable (P) [IsDedekindDomain P] (F : Type) [Field F] [Algebra P F]
  [IsFractionRing P F] [Algebra F L] [IsScalarTower P F L]
  [FiniteDimensional F L] [Algebra.IsSeparable F L]

include F in
theorem normalized : IsDedekindDomain (integralClosure P R) ∧
    Module.Finite P (integralClosure P R) ∧ IsFractionRing (integralClosure P R) L := by
  let C := integralClosure P R
  have : IsIntegralClosure C P L := normalization
  have : IsLocalization (Algebra.algebraMapSubmonoid C (nonZeroDivisors P)) L :=
    IsIntegralClosure.isLocalization P F L C
  refine ⟨IsIntegralClosure.isDedekindDomain P F L C,IsIntegralClosure.finite P F L C,
    IsFractionRing.of_field C L ?_⟩
  intro z
  obtain ⟨⟨a,b⟩,he⟩ := IsLocalization.surj (Algebra.algebraMapSubmonoid C (nonZeroDivisors P)) z
  exact ⟨a,b,(eq_div_iff (IsLocalization.map_units L b).ne_zero).mpr he⟩

end Integral

/-!
## Algebraic places over the affine line
-/

section Parameter

open scoped IntermediateField.algebraAdjoinAdjoin

variable {k R L : Type} [Field k] [IsAlgClosed k] [CommRing R] [Field L]
  [Algebra k L] [Algebra R L] [IsFractionRing R L] (T : Trait k R L)

theorem transcendental : Transcendental k (algebraMap R L T.t) := by
  intro h
  let z := algebraMap R L T.t
  let F := IntermediateField.adjoin k {z}
  have : Module.Finite k F := IntermediateField.adjoin.finiteDimensional h.isIntegral
  obtain ⟨a,ha⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := F)).2
    (IntermediateField.AdjoinSimple.gen k z)
  have he : algebraMap k L a = z := congrArg (fun v : F => (v : L)) ha
  have hn : z ≠ 0 := IsFractionRing.to_map_eq_zero_iff.not.mpr T.prime.ne_zero
  exact hn (T.parameter.symm.trans ((congrArg T.diff.op he.symm).trans (T.scalar a)))

abbrev P (k : Type) [Field k] := Polynomial k

variable [Algebra k R] [IsScalarTower k R L] [CharZero k] [IsDomain R] [IsDiscreteValuationRing R]

/-- The polynomial line maps to the place by the chosen uniformizer. -/
abbrev atParameter (k : Type) [Field k] [Algebra k R] (t : R) : Algebra (P k) R :=
  (Polynomial.aeval t : Polynomial k →ₐ[k] R).toRingHom.toAlgebra

theorem curve_normal :
    letI := atParameter k T.t
    letI := ((algebraMap R L).comp (algebraMap (P k) R)).toAlgebra
    IsDedekindDomain (integralClosure (P k) R) ∧ Module.Finite (P k) (integralClosure (P k) R) ∧
      IsFractionRing (integralClosure (P k) R) L := by
  let : Algebra _ _ := atParameter k T.t
  let : Algebra _ _ := ((algebraMap R L).comp (algebraMap (P k) R)).toAlgebra
  have : IsScalarTower (P k) R L := .of_algebraMap_eq fun _ => rfl
  let z := algebraMap R L T.t
  let F := IntermediateField.adjoin k {z}
  let A := Algebra.adjoin k {z}
  let q : P k ≃ₐ[k] A := Polynomial.algEquivOfTranscendental k z (transcendental T)
  let : Algebra A F := (Subalgebra.inclusion (IntermediateField.algebra_adjoin_le_adjoin k {z})).toAlgebra
  have : IsFractionRing A F := by unfold A F; infer_instance
  let : Algebra (P k) F := ((algebraMap A F).comp q.toRingEquiv.toRingHom).toAlgebra
  have : IsFractionRing (P k) F := IsFractionRing.of_ringEquiv_left q.toRingEquiv (fun _ => rfl)
  have : IsScalarTower (P k) F L := .of_algebraMap_eq fun x => by
    change algebraMap R L (Polynomial.aeval T.t x) = ((q x : A) : L)
    change algebraMap R L (Polynomial.aeval T.t x) = A.val (Polynomial.aeval ⟨z,_⟩ x)
    rw [← Polynomial.aeval_algHom_apply A.val]
    exact (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom k R L) T.t x).symm
  have : Module.Finite F L := T.finite
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  exact normalized (P k) F

end Parameter

end
end SharpPeriods.SpecializationTraits
