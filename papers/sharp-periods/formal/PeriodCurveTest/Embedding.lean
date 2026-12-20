module

public import PeriodCurveTest.Local
public import PeriodCurveTest.Differentiation
public import PeriodCurveTest.Uniqueness

@[expose] public section

/-!
# Meromorphic embeddings of curve function fields intertwine logarithmic derivatives
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.CurveTest

open scoped BigOperators
open SharpPeriods.Lattice

open scoped Topology
open Filter DiscGerm HolomorphicGerm

variable {R L : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field L]
  [Algebra ℂ R] [Algebra ℂ L] [Algebra R L] [IsScalarTower ℂ R L] [IsFractionRing R L]

structure Expansion (T : Trait ℂ R L) where
  lift : R →ₐ[ℂ] O
  parameter : lift T.t = X

theorem Trait.expansion (T : Trait ℂ R L) : Nonempty (Expansion T) := by
  obtain ⟨C⟩ := T.model
  obtain ⟨f,hf⟩ := C.convergent T.prime
  exact ⟨⟨f,hf⟩⟩

namespace Expansion

variable {T : Trait ℂ R L} (V : Expansion T)

def residue : R →+* ℂ := origin.comp V.lift.toRingHom

omit [IsScalarTower ℂ R L] [IsFractionRing R L] in
theorem residue_zero (x : R) : V.residue x = 0 ↔ T.t ∣ x :=
  convergent_order T.prime V.lift V.parameter x

def toField : R →+* K := inc.comp V.lift.toRingHom

omit [IsScalarTower ℂ R L] [IsFractionRing R L] in
theorem injective : Function.Injective V.toField :=
  (IsFractionRing.injective O K).comp (convergent_injective T.prime V.lift V.parameter)

def field : L →+* K := IsFractionRing.lift V.injective

omit [IsScalarTower ℂ R L] in
theorem regular (x : R) : V.field (algebraMap R L x) = inc (V.lift x) :=
  IsFractionRing.lift_algebraMap V.injective x

omit [IsScalarTower ℂ R L] in
theorem variable_eq : V.field (algebraMap R L T.t) = inc X := by rw [V.regular,V.parameter]

theorem constant_eq (z : ℂ) : V.field (algebraMap ℂ L z) = inc (constant z) := by
  rw [IsScalarTower.algebraMap_apply ℂ R L,V.regular,V.lift.commutes]
  rfl

theorem chain (x : L) : euler.op (V.field x) = V.field (T.diff.op x) := by
  have : CharZero L := charZero_of_injective_ringHom (algebraMap ℂ L).injective
  refine unique_curve V.field T.diff euler T.finite ?_ ?_ x
  · intro z; rw [T.scalar,map_zero,V.constant_eq,euler_const]
  · rw [T.parameter,V.variable_eq,euler_X]

theorem logarithmic {x : L} {f : ℂ → ℂ} (h : Rep (V.field x) f) :
    Rep (V.field (T.diff.op x)) (fun z => z * deriv f z) :=
  V.chain x ▸ h.logarithmic

end Expansion

end SharpPeriods.CurveTest
