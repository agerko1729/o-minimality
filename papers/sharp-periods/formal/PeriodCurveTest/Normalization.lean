module

public import PeriodCurveTest.Model
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.Valuation.Integral

@[expose] public section

/-!
# Every trait of a complex curve comes from an algebraic closed point
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.CurveTest

open scoped BigOperators
open SharpPeriods.Lattice

open Polynomial IntermediateField

section Ground

variable {k R L : Type} [Field k] [CommRing R] [Field L] [Algebra k L]

def variableOf (x : L) : adjoin k {x} := ⟨x,mem_adjoin_simple_self k x⟩

@[instance_reducible] def simpleAlgebra (x : L) : Algebra (Polynomial k) (adjoin k {x}) :=
  (aeval (variableOf (k := k) x)).toRingHom.toAlgebra

theorem simple_fraction {x : L} (hx : Transcendental k x) :
    letI := simpleAlgebra (k := k) x
    IsFractionRing (Polynomial k) (adjoin k {x}) := by
  let A := Polynomial k
  let B := adjoin k {x}
  let : Algebra A B := simpleAlgebra x
  have he (p : A) : (algebraMap A B p : L) = aeval x p :=
    (aeval_algHom_apply B.val (variableOf x) p).symm
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective _ _).mpr (fun p q h =>
    (transcendental_iff_injective.mp hx) (by rw [← he,← he,h]))
  apply IsFractionRing.of_field A B
  intro y
  obtain ⟨p,q,h⟩ := (mem_adjoin_simple_iff k _).mp y.property
  refine ⟨p,q,Subtype.ext ?_⟩
  change (y:L) = (algebraMap A B p:L) / (algebraMap A B q:L)
  rwa [he,he]

variable [Algebra R L] [Algebra k R] [IsScalarTower k R L] [IsFractionRing R L]

theorem transcendental [IsAlgClosed k] {t : R} (ht : t ≠ 0) (hn : ¬IsUnit t) :
    Transcendental k (algebraMap R L t) := by
  intro h
  let B := adjoin k {algebraMap R L t}
  let : Module.Finite k B := adjoin.finiteDimensional h.isIntegral
  obtain ⟨c,hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k)).2
    (variableOf (k := k) (algebraMap R L t))
  have he : algebraMap k R c = t := IsFractionRing.injective R L (by
    rw [← IsScalarTower.algebraMap_apply k R L]; exact congrArg Subtype.val hc)
  have hx : c ≠ 0 := fun e => ht (he.symm.trans (by rw [e,map_zero]))
  exact hn (he ▸ (isUnit_iff_ne_zero.mpr hx).map (algebraMap k R))

end Ground

section Normal

variable {k R L : Type} [Field k] [IsAlgClosed k] [CharZero k]
  [CommRing R] [IsDomain R] [IsLocalRing R] [IsIntegrallyClosed R]
  [Field L] [Algebra k R] [Algebra k L] [Algebra R L]
  [IsScalarTower k R L] [IsFractionRing R L]

/-- Normalize the affine line in the function field. Every local,
integrally closed overring in which the parameter is a nonunit
is already the local ring at its center on this curve. -/
theorem normalize {t : R} (ht : t ≠ 0) (hn : ¬IsUnit t)
    (h : Module.Finite (adjoin k {algebraMap R L t}) L) : Nonempty (Model k R) := by
  let A := Polynomial k
  let x := algebraMap R L t
  let K := adjoin k {x}
  let : Algebra A K := simpleAlgebra x
  let : Algebra A R := (aeval t).toRingHom.toAlgebra
  let : Algebra A L := (aeval x).toRingHom.toAlgebra
  let : IsScalarTower A R L := IsScalarTower.of_algebraMap_eq (aeval_algHom_apply (IsScalarTower.toAlgHom k R L) t)
  let : IsScalarTower A K L := IsScalarTower.of_algebraMap_eq (aeval_algHom_apply K.val (variableOf x))
  let : IsScalarTower k A R := IsScalarTower.of_algebraMap_eq (fun c => (aeval_C t c).symm)
  let : IsFractionRing A K := simple_fraction (transcendental ht hn)
  let : Module.Finite K L := h
  let B := integralClosure A R
  have : IsScalarTower B R L := inferInstance
  have : IsScalarTower A B L := inferInstance
  let : IsIntegralClosure B A L :=
    { algebraMap_injective := (IsFractionRing.injective R L).comp Subtype.val_injective
      isIntegral_iff := by
        intro z
        constructor
        · intro hz
          obtain ⟨y,rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp (hz.tower_top (A := R))
          have hy : IsIntegral A y := isIntegral_algebraMap_iff.mp hz
          exact ⟨⟨y,hy⟩,rfl⟩
        · rintro ⟨y,rfl⟩
          exact (show IsIntegral A (y:R) from y.property).algebraMap }
  let : IsFractionRing B L := IsIntegralClosure.isFractionRing_of_finite_extension A K L B
  let : IsDedekindDomain B := IsIntegralClosure.isDedekindDomain A K L B
  let : Module.Finite A B := IsIntegralClosure.finite A K L B
  let : Algebra.FiniteType k B := Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  have he : algebraMap B R (algebraMap A B X) = t := aeval_X t
  exact local_model (L := L) (algebraMap A B X)
    (fun h => ht (he.symm.trans (by rw [h,map_zero]))) (he.symm ▸ hn)

theorem Trait.model (T : Trait k R L) : Nonempty (Model k R) :=
  normalize T.prime.ne_zero T.prime.not_isUnit T.finite

end Normal

end SharpPeriods.CurveTest
