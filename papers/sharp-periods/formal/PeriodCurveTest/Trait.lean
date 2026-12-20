module

public import PeriodNearby.Trait
public import PeriodGeometry.FractionDerivation
public import Mathlib.Basic.Complex.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

@[expose] public section

/-!
# Pulling a matrix one-form to the function field of an algebraic curve
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.CurveTest

open scoped BigOperators
open SharpPeriods.Lattice

variable {k R L : Type} [Field k] [CharZero k] [CommRing R] [IsDomain R]
  [IsDiscreteValuationRing R] [Field L] [Algebra k R] [Algebra k L] [Algebra R L]
  [IsScalarTower k R L] [IsFractionRing R L]

/-- A place of a one-variable function field and the derivation
$t\,d/dt$ at a local parameter. No center on the affine scheme
being tested is required. -/
structure Trait (k R L : Type) [Field k] [CommRing R] [Field L] [Algebra k L] [Algebra R L] where
  t : R
  prime : Irreducible t
  finite : Module.Finite (IntermediateField.adjoin k {algebraMap R L t}) L
  diff : RingDerivative L
  scalar : ∀ c : k, diff.op (algebraMap k L c) = 0
  parameter : diff.op (algebraMap R L t) = algebraMap R L t
  regular : ∀ x : R, ∃ y : R, diff.op (algebraMap R L x) = algebraMap R L (t*y)

namespace Trait

variable (T : Trait k R L) {r : ℕ} (B : Matrix (Fin r) (Fin r) L)

def operator : Row L r →+ Row L r where
  toFun x j := T.diff.op (x j) + ∑ i, x i * B i j
  map_zero' := by ext j; simp
  map_add' x y := by ext j; simp only [Pi.add_apply,map_add,add_mul,Finset.sum_add_distrib]; abel

omit [CharZero k] [IsDomain R] [IsDiscreteValuationRing R] [Algebra k R]
  [IsScalarTower k R L] [IsFractionRing R L] in
theorem product (a : L) (x : Row L r) :
    T.operator B (a • x) = T.diff.op a • x + a • T.operator B x := by
  ext j
  change T.diff.op (a * x j) + ∑ i, (a * x i) * B i j =
    T.diff.op a * x j + a * (T.diff.op (x j) + ∑ i, x i * B i j)
  rw [T.diff.product,mul_add,Finset.mul_sum,add_assoc]
  simp only [mul_assoc]

def euler : EulerOp R (Row L r) where
  t := T.t
  constants := (algebraMap k R).comp (Rat.castHom k)
  op := T.operator B
  linear a x := by
    rw [← IsScalarTower.algebraMap_smul L, T.product, RingHom.comp_apply,
      ← IsScalarTower.algebraMap_apply k R L, T.scalar,zero_smul,zero_add]
    rw [IsScalarTower.algebraMap_apply k R L,IsScalarTower.algebraMap_smul]
  shift x := by
    rw [← IsScalarTower.algebraMap_smul L,T.product,T.parameter]
    simp only [IsScalarTower.algebraMap_smul]

variable {K : Type} [CommRing K] {n : ℕ}
  (u : Fin n → K) (Y : Fin n → Matrix (Fin r) (Fin r) K) (f : K →+* L)

def matrix : Matrix (Fin r) (Fin r) L := fun a b =>
  ∑ i, T.diff.op (f (u i)) * f (Y i a b)

def pull : EulerOp R (Row L r) := T.euler (T.matrix u Y f)

end Trait

variable {K : Type} [CommRing K] [Algebra ℂ K] {n r : ℕ}
  (u : Fin n → K) (Y : Fin n → Matrix (Fin r) (Fin r) K)

/-- Regular singularity with rational exponents on pullbacks along
algebraic curves. A map to the fraction field can have poles at the
place, so the test includes points at infinity. -/
def Test : Prop :=
  ∀ (R L : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field L]
    [Algebra ℂ R] [Algebra ℂ L] [Algebra R L] [IsScalarTower ℂ R L] [IsFractionRing R L]
    (T : Trait ℂ R L) (f : K →ₐ[ℂ] L), Nearby.Regular (T.pull u Y f.toRingHom)

end SharpPeriods.CurveTest
