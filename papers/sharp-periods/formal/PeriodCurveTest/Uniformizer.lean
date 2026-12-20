module

public import PeriodCurveTest.Normalization
public import PeriodCurveTest.ValuedDerivative
public import PeriodPoint.Field

@[expose] public section

/-!
# The differential trait of each closed point of a normal affine curve
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.CurveTest

open scoped BigOperators
open SharpPeriods.Lattice

open IntermediateField

namespace Model

variable {k R L : Type} [Field k] [IsAlgClosed k]
  [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field L] [Algebra k R] [Algebra k L] [Algebra R L]
  [IsScalarTower k R L] [IsFractionRing R L]
  (C : Model k R) {t : R} (ht : Irreducible t)

local notation "φ" => algebraMap R L

include C

omit [IsAlgClosed k] [IsDomain R] [IsDiscreteValuationRing R] in
theorem essential_field : Algebra.EssFiniteType k L := by
  have := C.essential
  have := Algebra.EssFiniteType.of_isLocalization L (nonZeroDivisors R)
  exact Algebra.EssFiniteType.comp k R L

include ht

theorem finite_parameter : Module.Finite (adjoin k {φ t}) L := by
  let F := adjoin k {φ t}
  have := C.essential_field (L := L)
  have : Algebra.EssFiniteType F L := Algebra.EssFiniteType.of_comp k F L
  have : Algebra.FormallyUnramified F L := by
    apply Point.unramified
    intro D h
    have hc (c : k) : D.op (algebraMap k L c) = 0 := h (algebraMap k F c)
    exact killed ht D hc C (h (variableOf (k := k) (φ t)))
  exact Algebra.FormallyUnramified.finite_of_free F L

theorem moving : ∃ D : RingDerivative L, (∀ c : k, D.op (algebraMap k L c) = 0) ∧ D.op (φ t) ≠ 0 := by
  by_contra! h
  have := C.essential_field (L := L)
  have := Point.unramified k L (fun D hc => killed ht D hc C (h D hc))
  have := Algebra.FormallyUnramified.finite_of_free k L
  exact transcendental (k := k) (L := L) ht.ne_zero ht.not_isUnit (Algebra.IsAlgebraic.isAlgebraic _)

/-- Every local parameter defines an Euler operator. -/
theorem trait : ∃ T : Trait k R L, T.t = t := by
  obtain ⟨D,hc,hp⟩ := C.moving (L := L) ht
  let E := scale D (φ t / D.op (φ t))
  have he (c : k) : E.op (algebraMap k L c) = 0 := by
    change _ * D.op (algebraMap k L c) = 0
    rw [hc,mul_zero]
  have hn : E.op (φ t) = φ t := div_mul_cancel₀ _ hp
  exact ⟨⟨t,ht,C.finite_parameter ht,E,he,hn,preserve ht E he C (a := 1) (by rw [mul_one,hn])⟩,rfl⟩

end Model

end SharpPeriods.CurveTest
